"""Build the library and audit its public names and all kernel declarations.

The source and kernel scans cover both projects and the vendored libraries.
Each project has its own import graph and namespace. The common mathematical
modules keep their published paths. Only these modules and vendored libraries
may be shared. The audit checks public names and every compiled declaration.
scripts/check_public.py first checks that no file contains local paths, addresses or tokens.
The final steps lint docstrings and compile the Lean examples in the documentation.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "scripts"))
from libraries import AXIOMS, LIBRARIES, PROJECTS, VENDORED  # noqa: E402
from check_public import FORBIDDEN, check as check_public  # noqa: E402

VENDOR = ROOT / "vendor"
ALLOWED = set(AXIOMS)
# Public declarations in a flat project namespace. Names with a further
# namespace are written in full (`theorem IsPSHOn.add`), not inside an inner `namespace`
# block, because the pattern does not follow such blocks. Unnamed instances do not match;
# the kernel audit covers them. A separate check below verifies the import graph, including
# files without theorems.
DECLARATION = re.compile(
    r"^(?:@\[[^\]]+\] *)?(?:(?:noncomputable|protected) +)*"
    r"(?:theorem|lemma|def|abbrev|structure|class(?: +inductive)?|inductive"
    r"|instance(?: +\(priority[^)]*\))?) +([^\s:(\[{]+?)(?=\.\{|[\s:(\[{]|$)"
)
NAMESPACE = re.compile(r"^namespace +(\S+)")

# The directories of KahlerExtension from the general layer to the main theorems, each with
# the other directories it may import. An entry may name only earlier entries, so the
# directories cannot depend on each other in a cycle. MainTheorems is a single module.
KAHLER = {
    "Foundations": [],
    "OhsawaTakegoshi": ["Foundations"],
    "Cutoffs": ["Foundations"],
    "Localization": ["Foundations", "Cutoffs"],
    "Ambient": ["Foundations", "Cutoffs"],
    "Contact": ["Foundations", "Cutoffs", "Localization", "Ambient"],
    "Extension": ["Foundations", "OhsawaTakegoshi", "Cutoffs", "Localization", "Ambient", "Contact"],
    "Envelope": ["Foundations", "Cutoffs", "Ambient", "Contact"],
    "Examples": ["Foundations", "Cutoffs"],
}
CONVERSE = {
    "Plane": [],
    "Basic": ["Plane"],
    "Lines": ["Plane", "Basic"],
    "Envelope": ["Plane", "Basic", "Lines"],
    "Sections": ["Plane", "Basic", "Lines", "Envelope"],
    "Weights": ["Plane", "Basic", "Lines", "Envelope", "Sections"],
    "Separation": ["Plane", "Basic", "Lines", "Envelope", "Sections", "Weights"],
}
LAYERS = {"KahlerExtension": KAHLER, "OTConverse": CONVERSE}
for graph in LAYERS.values():
    graph["MainTheorems"] = list(graph)

# General results used by both papers. Keep the published module names and
# enforce closure of this list under project imports, including private imports.
SHARED_TREES = ("KahlerExtension.Foundations.", "KahlerExtension.OhsawaTakegoshi.")
SHARED_MODULES = {
    "KahlerExtension.Ambient.Division",
    "KahlerExtension.Ambient.ExtendsPSH",
    "KahlerExtension.Ambient.HolExtension",
    "KahlerExtension.Cutoffs.LocalContinuation",
    "KahlerExtension.Cutoffs.LocalExtension",
    "KahlerExtension.Cutoffs.LocalRemoval",
    "KahlerExtension.Envelope.CousinDivision",
    "KahlerExtension.Envelope.Over",
    "KahlerExtension.Envelope.OverAlgebra",
    "KahlerExtension.Envelope.PSHComparison",
    "KahlerExtension.Envelope.Riemann",
    "KahlerExtension.Extension.WeightBot",
}


def shared(module):
    return module.startswith(SHARED_TREES) or module in SHARED_MODULES


# The only project modules that may import the vendored code. Any other use of an external
# result goes through the theorems of these modules.
VENDORED_USE = {
    "OTConverse.Envelope.Holomorphy",
    "KahlerExtension.Envelope.CousinDivision",
    "KahlerExtension.Foundations.Potentials.BallPotential",
    "KahlerExtension.Foundations.Potentials.Newton",
    "KahlerExtension.Foundations.Potentials.Pluriharmonic",
    "KahlerExtension.Foundations.Potentials.RadialKernel",
    "KahlerExtension.Foundations.Potentials.SmoothPotential",
    "KahlerExtension.Foundations.Weak.BarTransport",
    "KahlerExtension.OhsawaTakegoshi.NormalSolver",
}


# Check generated declarations and private helpers too. Include the root
# even if the root does not introduce any constants.
AUDIT = "".join(f"import {name}\n" for name in PROJECTS) + """import Lean.Util.CollectAxioms
import Lean.Elab.Command
open Lean in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if __LIBRARIES__.any (·.isPrefixOf m) then
      for n in data.constNames do
        let deps ← collectAxioms n
        for dep in deps do
          unless __ALLOWED__.contains dep do
            throwError "Unexpected dependency {dep} in {m}, {n}"
      IO.println s!"library-audit {m} {data.constNames.size}"
"""
for key, items in {"__ALLOWED__": sorted(ALLOWED), "__LIBRARIES__": LIBRARIES}.items():
    AUDIT = AUDIT.replace(key, "#[" + ", ".join("`" + n for n in items) + "]")


def code_lines(source):
    """Strip comments for the import and declaration index and the vendored source scan.

    Multiline comments can contain lines resembling declarations. The kernel
    audit below uses the imported module data independently of this index.
    """
    depth = 0
    tokens = re.compile(r'/-|--|"(?:[^"\\]|\\.)*"')
    delimiters = re.compile(r"/-|-/")
    for line in source.splitlines():
        start = 0
        code = []
        while match := (delimiters if depth else tokens).search(line, start):
            if not depth:
                code.append(line[start:match.start()])
                if match[0] == "--":
                    start = len(line)
                    break
                code.append(" " if match[0] == "/-" else match[0])
            if match[0] == "/-":
                depth += 1
            elif match[0] == "-/":
                depth -= 1
            start = match.end()
        if not depth:
            code.append(line[start:])
        yield "".join(code).rstrip()
    if depth:
        raise SystemExit("Unclosed block comment in the source index")


IMPORT = re.compile(r"(?:public )?(?:meta )?import (?:all )?(\S+)")


def check_layers(imports):
    """Check the direct imports of the project modules against LAYERS and VENDORED_USE.

    The root module only collects the others, so no module may import it.
    """
    if set(LAYERS) != set(PROJECTS):
        raise SystemExit("Each project needs a layer table")
    for project, graph in LAYERS.items():
        for index, (layer, allowed) in enumerate(graph.items()):
            if later := set(allowed) - set(list(graph)[:index]):
                raise SystemExit(f"{project}.{layer} names {sorted(later)}, which are not earlier layers")
    problems = [f"Unknown shared module {name}" for name in sorted(SHARED_MODULES - imports.keys())]
    vendored_use = set()
    for module, targets in sorted(imports.items()):
        project, *parts = module.split(".")
        if project in VENDORED:
            problems += [f"{module} imports {t}" for t in sorted(targets) if t.split(".")[0] not in VENDORED]
            continue
        if not parts:
            problems += [f"{module} imports {t}" for t in sorted(targets) if not t.startswith(project + ".")]
            continue
        graph = LAYERS[project]
        layer = parts[0]
        if layer not in graph or (len(parts) == 1) != (layer == "MainTheorems"):
            problems.append(f"{module} belongs to no directory of LAYERS")
            continue
        for target in sorted(targets):
            library, *path = target.split(".")
            if library in VENDORED:
                vendored_use.add(module)
            elif shared(module) and not shared(target):
                problems.append(f"Shared module {module} imports {target}")
            elif library != project:
                if not shared(target):
                    problems.append(f"{module} imports {target} from another paper")
            elif not path or path[0] not in [layer, *graph[layer]]:
                problems.append(f"{module} imports {target}")
    problems += [f"{module} imports vendored code" for module in sorted(vendored_use - VENDORED_USE)]
    problems += [f"VENDORED_USE: {module} imports no vendored code" for module in sorted(VENDORED_USE - vendored_use)]
    if problems:
        raise SystemExit("Import rules violated:\n" + "\n".join(problems))
    return sum(module.split(".")[0] in PROJECTS and "." in module for module in imports)


def check_sources():
    """Catch placeholders even in a file omitted from the root import."""
    mathlib = set()
    names = []
    imports = {}
    sources = []
    for project in PROJECTS:
        sources.append((ROOT, ROOT / (project + ".lean")))
        sources += [(ROOT, path) for path in sorted((ROOT / project).rglob("*.lean"))]
    sources += [(VENDOR, path) for library in VENDORED for path in sorted((VENDOR / library).rglob("*.lean"))]
    for base, path in sources:
        module = ".".join(path.relative_to(base).with_suffix("").parts)
        library = module.split(".")[0]
        imports[module] = set()
        source = path.read_text(encoding="utf-8")
        code = list(code_lines(source))
        # The upstream prose of the vendored files uses these words, so only their code is scanned.
        scanned = code if base == VENDOR else source.splitlines()
        for line_no, line in enumerate(scanned, 1):
            if FORBIDDEN.search(line):
                raise SystemExit(f"{path.relative_to(ROOT)}:{line_no}: {line}")
        for line in code:
            if match := IMPORT.fullmatch(line):
                if match[1].startswith("Mathlib."):
                    mathlib.add(match[1])
                elif match[1].split(".")[0] in LIBRARIES:
                    imports[module].add(match[1])
            if base == ROOT and (ns := NAMESPACE.match(line)) and ns[1] != library:
                raise SystemExit(f"{path.relative_to(ROOT)}: write names in full instead of {line!r}")
            if base == ROOT and (match := DECLARATION.match(line)):
                names.append(library + "." + match[1])
    reached = set()
    for project in PROJECTS:
        pending = [project]
        seen = set()
        while pending:
            module = pending.pop()
            if module not in seen:
                seen.add(module)
                pending.extend(imports[module])
        if missing := {m for m in imports.keys() - seen if m.startswith(project + ".")}:
            raise SystemExit(f"Modules missing from the import graph of {project}: {sorted(missing)}")
        reached.update(seen)
    if missing := imports.keys() - reached:
        raise SystemExit(f"Unreached vendored modules: {sorted(missing)}")
    if not names or len(names) != len(set(names)):
        raise SystemExit("Empty or ambiguous list of declarations")
    layered = check_layers(imports)
    print(f"Checked the import rules for {layered} modules in {sum(map(len, LAYERS.values()))} layers; "
          f"{len(VENDORED_USE)} modules import vendored code.")
    return sorted(mathlib), names, set(imports)


def run(*command, quiet=False):
    result = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    failed = result.returncode or re.search(r"declaration uses .sorry.", result.stdout)
    if failed or not quiet:
        print(result.stdout, end="")
    if failed:
        raise SystemExit(result.returncode or 1)
    return result.stdout


def check_axioms(names, modules, verbose=False):
    with tempfile.TemporaryDirectory() as directory:
        query = Path(directory) / "Check.lean"
        query.write_text(AUDIT + "".join(f"#print axioms {name}\n" for name in names), encoding="utf-8")
        output = run("lake", "env", "lean", str(query), quiet=not verbose)
    counts = re.findall(r"^library-audit (\S+) (\d+)$", output, re.M)
    if sorted(mod for mod, _ in counts) != sorted(modules):
        raise SystemExit("Incomplete or unexpected project module audit. See --verbose for the full report.")
    reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output)
    if sorted(name for name, _ in reports) != sorted(names):
        raise SystemExit("Incomplete or unexpected axiom report. See --verbose for the full report.")
    for name, deps in reports:
        unexpected = {axiom.strip() for axiom in deps.split(",") if axiom.strip()} - ALLOWED
        if unexpected:
            raise SystemExit(f"{name} depends on {sorted(unexpected)}")
    return {library: (len(sizes), sum(sizes)) for library in LIBRARIES
            if (sizes := [int(count) for module, count in counts if module.split(".")[0] == library])}


def lean_examples(path):
    """Yield each top-level Lean block and its opening line in a Markdown document."""
    lines = iter(enumerate(path.read_text(encoding="utf-8").splitlines(), 1))
    for number, line in lines:
        if line.rstrip() != "```lean":
            continue
        block = []
        for _, code in lines:
            if code.rstrip() == "```":
                break
            block.append(code)
        else:
            raise SystemExit(f"{path.name}:{number}: unclosed Lean example")
        if not any(code.strip() for code in block):
            raise SystemExit(f"{path.name}:{number}: empty Lean example")
        yield number, "\n".join(block) + "\n"


def check_docs(verbose=False):
    """Keep each example independent, including its choice of imports."""
    lean = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true"]
    run(*lean, "scripts/Lint.lean", quiet=not verbose)
    count = 0
    with tempfile.TemporaryDirectory() as directory:
        for path in sorted(ROOT.glob("*.md")):
            for number, source in lean_examples(path):
                query = Path(directory) / f"Example{count}.lean"
                query.write_text(source, encoding="utf-8")
                try:
                    run(*lean, str(query), quiet=not verbose)
                except SystemExit as err:
                    raise SystemExit(f"Example failed in {path.name}:{number}") from err
                count += 1
    if not count:
        raise SystemExit("No Lean examples found in the documentation")
    print(f"Checked the documentation linters and compiled {count} independent Lean examples.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="Fetch the cache for direct Mathlib imports")
    parser.add_argument("--verbose", action="store_true", help="Show each axiom report and example output")
    args = parser.parse_args()
    print(f"Checked {check_public()} files for local paths, addresses and tokens.")
    modules, names, audited_modules = check_sources()
    if args.fetch:
        if not modules:
            raise SystemExit("No Mathlib imports found")
        subprocess.run(["lake", "exe", "cache", "get", *modules], cwd=ROOT, check=True,
                       env={**os.environ, "MATHLIB_NO_CACHE_ON_UPDATE": "1"})
    run("lake", "build", *LIBRARIES, "Batteries.Linter")
    totals = check_axioms(names, audited_modules, args.verbose)
    for project in PROJECTS:
        named = sum(n.startswith(project + ".") for n in names)
        print(f"Audited {named} named declarations of {project}.")
    for library, (modules_count, count) in totals.items():
        print(f"Audited {count} total declarations in {modules_count} modules of {library}.")
    print(f"Audited {sum(count for _, count in totals.values())} total declarations "
          f"in {len(audited_modules)} modules including the roots.")
    check_docs(args.verbose)
