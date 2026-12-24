/-
Elaborates one source file against compiled `.olean` files and writes, as JSON, what `shake.py`
needs to delete unused declarations.

Usage: analyze <module name> <source file> <output.json> <library roots, comma separated>
               [option=value ...]

For every top-level command the output has the byte range, the syntax kind, the scope depth and
namespace after the command, the constants it introduces, and the library constants that its source
refers to. The references come from the elaboration data (every identifier the elaborator resolved,
including the arguments of `simp [...]`), from the syntax kinds (uses of notation) and from the
diagnostics (`simp` and `dsimp` lemmas that leave no trace in the proof term).
For every constant it has the constants of its type and value. Only constants of the libraries
and of the file itself are listed.
-/
import Lean
open Lean Elab

/-- Names of constants and declarations that an info tree mentions. -/
partial def treeRefs (t : InfoTree) (acc : NameSet) : NameSet :=
  match t with
  | .context _ t => treeRefs t acc
  | .hole _ => acc
  | .node i ts =>
    let acc := match i with
      | .ofTermInfo i => match i.expr.getAppFn with
        | .const n _ => acc.insert n
        | .proj n .. => acc.insert n
        | _ => acc
      | .ofDelabTermInfo i => match i.expr.getAppFn with
        | .const n _ => acc.insert n
        | _ => acc
      | .ofFieldInfo i => acc.insert i.projName
      | _ => acc
    let acc := if i.stx.isMissing then acc else match i with
      | .ofMacroExpansionInfo i => kinds i.output acc
      | _ => acc
    ts.foldl (fun acc t => treeRefs t acc) acc
where
  kinds (stx : Syntax) (acc : NameSet) : NameSet :=
    match stx with
    | .node _ k args => args.foldl (fun acc s => kinds s acc) (acc.insert k)
    | _ => acc

/-- The lemmas listed under `[simp] used theorems` in the output of `set_option diagnostics true`.
The other sections also list lemmas and instances that were only tried. -/
def diagNames (msg : String) : Array String := Id.run do
  let mut out := #[]
  let mut used := false
  for line in msg.splitOn "\n" do
    if (line.splitOn "[").length > 1 && (line.splitOn " ↦ ").length == 1 then
      used := (line.splitOn "[simp] used theorems").length > 1
    else if used then
      if let l :: _ :: _ := line.splitOn " ↦ " then
        if let some w := (l.splitOn " ").getLast? then
          out := out.push w
  return out

def jnames (ns : Array Name) : Json :=
  .arr ((ns.map (·.toString (escape := false))).qsort (· < ·) |>.map Json.str)

unsafe def main (args : List String) : IO UInt32 := do
  let modStr :: file :: out :: roots :: optArgs := args | throw <| .userError "bad arguments"
  let mod := modStr.toName
  let roots := (roots.splitOn ",").map String.toName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile file
  let ictx := Parser.mkInputContext input file
  let (headerStx, pstate, msgs) ← Parser.parseHeader ictx
  let header : HeaderSyntax := ⟨headerStx⟩
  let mut opts : Options := ({} : Options).insert `Elab.async (.ofBool false)
  for a in optArgs do
    let [k, v] := a.splitOn "=" | throw <| .userError s!"bad option {a}"
    opts := opts.insert k.toName <| match v with
      | "true" => .ofBool true
      | "false" => .ofBool false
      | _ => .ofNat v.toNat!
  let (env, msgs) ← processHeaderCore header.startPos header.imports header.isModule opts msgs ictx
    (leakEnv := true) (mainModule := mod)
  let modNames := env.header.moduleNames
  let isLibMod (m : Name) : Bool := roots.any (·.isPrefixOf m)
  let ownPrefix (e : Environment) (n : Name) : Bool :=
    (e.getModuleIdxFor? n).isNone && ((e.setExporting false).find? n).isSome
  let relevant (e : Environment) (n : Name) : Bool :=
    match e.getModuleIdxFor? n with
    | some i => isLibMod modNames[i.toNat]!
    | none => ownPrefix e n
  let cmd0 := Command.mkState env msgs opts
  let cmd0 := { cmd0 with infoState.enabled := true }
  let mut st : Frontend.State := { commandState := cmd0, parserState := pstate, cmdPos := pstate.pos }
  let mut seen : NameSet := {}
  let mut cmds : Array Json := #[]
  let mut consts : Array (String × Json) := #[]
  let mut external : NameMap Name := {}
  let mut done := false
  let mut errors : Array String := #[]
  while !done do
    let before := st.commandState.scopes.length
    let (d, st') ← ((Frontend.processCommand).run { inputCtx := ictx }).run st
    done := d
    let cs := st'.commandState
    let stx := st'.commands.back!
    let e := cs.env.setExporting false
    -- constants introduced by the command
    let mut own : Array Name := #[]
    for (n, _) in e.toKernelEnv.constants.map₂.toList do
      unless seen.contains n do own := own.push n
    for n in own do seen := seen.insert n
    -- references in the source
    let mut refs : NameSet := treeRefs.kinds stx {}
    for t in cs.infoState.substituteLazy.get.trees do refs := treeRefs t refs
    let mut diag : Array String := #[]
    for m in cs.messages.toList do
      let s ← m.data.toString
      if m.severity matches .error then errors := errors.push s!"{m.pos.line}: {s}"
      diag := diag ++ diagNames s
    let scope := cs.scopes.head!
    let mut deps : NameSet := {}
    for n in own do
      let some ci := e.find? n | continue
      let mut used := ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
      if let .inductInfo i := ci then used := used ++ i.ctors.toArray
      used := used.filter (fun u => u != n && relevant e u)
      for u in used do deps := deps.insert u
      let ranged := (declRangeExt.find? (level := .server) e n).isSome || declRangeExt.contains (asyncMode := .local) e n
      let user := (privateToUserName? n).getD n
      consts := consts.push (n.toString (escape := false), json%
        { ranged : $ranged, internal : $(n.isInternalDetail || user.isInternalDetail),
          deps : $(jnames used) })
    let srcRefs := refs.toArray.filter (relevant e)
    for u in srcRefs ++ deps.toArray do
      if let some i := e.getModuleIdxFor? u then external := external.insert u modNames[i.toNat]!
    -- resolve the names in the diagnostics
    let mut diagRefs : NameSet := {}
    for s in diag do
      let n := s.toName
      let cands := #[n, scope.currNamespace ++ n, mkPrivateName e n, mkPrivateName e (scope.currNamespace ++ n)]
      for c in cands do
        if (e.find? c).isSome && relevant e c then
          diagRefs := diagRefs.insert c
          if let some i := e.getModuleIdxFor? c then external := external.insert c modNames[i.toNat]!
          break
    let r := stx.getRange?.getD ⟨st'.cmdPos, st'.cmdPos⟩
    cmds := cmds.push <| json%
      { kind : $(stx.getKind.toString), start : $(r.start.byteIdx), stop : $(r.stop.byteIdx),
        scopesBefore : $before, scopes : $(cs.scopes.length),
        ns : $(scope.currNamespace.toString),
        own : $(jnames own), refs : $(jnames srcRefs), diag : $(jnames diagRefs.toArray) }
    st := { st' with
      commands := #[]
      commandState := { cs with messages := {}, infoState := { enabled := true } } }
  let imports := (HeaderSyntax.imports header (includeInit := false)).map fun i => json%
    { module : $(i.module.toString), isPublic : $(i.isExported), all : $(i.importAll), isMeta : $(i.isMeta) }
  let ext := external.toList.map fun (n, m) => (n.toString (escape := false), Json.str m.toString)
  IO.FS.writeFile out <| (json%
    { module : $modStr, isModule : $(header.isModule), imports : $imports, commands : $cmds,
      errors : $errors, consts : $(Json.mkObj consts.toList), external : $(Json.mkObj ext) }).compress
  return if errors.isEmpty then 0 else 1
