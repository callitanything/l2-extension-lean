"""Build the library and audit its public names and all kernel declarations.

The kernel audit and the source scan cover KahlerExtension and the vendored copies of
PaperLib and TauCeti. The list of named declarations covers KahlerExtension only.
The source scan also checks which directories of KahlerExtension import each other
(LAYERS) and which modules import the vendored code (VENDORED_USE).
scripts/check_public.py first checks that no file contains local paths, addresses or tokens.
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
from check_public import FORBIDDEN, check as check_public  # noqa: E402

VENDOR = ROOT / "vendor"
VENDORED = ["PaperLib", "TauCeti"]
LIBRARIES = ["KahlerExtension", *VENDORED]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
# Public declarations in the flat KahlerExtension namespace. Names with a further
# namespace are written in full (`theorem IsPSHOn.add`), not inside an inner `namespace`
# block, because the pattern does not follow such blocks. Unnamed instances do not match;
# the kernel audit covers them. A separate check below verifies the import graph, including
# files without theorems.
DECLARATION = re.compile(
    r"^(?:@\[[^\]]+\] *)?(?:(?:noncomputable|protected) +)*"
    r"(?:theorem|lemma|def|abbrev|structure|class(?: +inductive)?|inductive"
    r"|instance(?: +\(priority[^)]*\))?) +([^\s:(\[{]+?)(?=\.\{|[\s:(\[{]|$)"
)
INNER_NAMESPACE = re.compile(r"^namespace +(?!KahlerExtension$)")

# The directories of KahlerExtension from the general layer to the main theorems, each with
# the other directories it may import. An entry may name only earlier entries, so the
# directories cannot depend on each other in a cycle. MainTheorems is a single module.
LAYERS = {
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
LAYERS["MainTheorems"] = list(LAYERS)

# The only project modules that may import the vendored code. Any other use of an external
# result goes through the theorems of these modules.
VENDORED_USE = {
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
AUDIT = """import KahlerExtension
import Lean.Util.CollectAxioms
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
      IO.println s!"KahlerExtension-audit {m} {data.constNames.size}"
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
    layers = list(LAYERS)
    for index, (layer, allowed) in enumerate(LAYERS.items()):
        if later := set(allowed) - set(layers[:index]):
            raise SystemExit(f"LAYERS: {layer} names {sorted(later)}, which are not earlier entries")
    problems = []
    vendored_use = set()
    for module, targets in sorted(imports.items()):
        parts = module.split(".")
        if parts[0] in VENDORED:
            problems += [f"{module} imports {t}" for t in sorted(targets) if t.split(".")[0] not in VENDORED]
            continue
        if len(parts) == 1:
            continue
        if parts[1] not in LAYERS or (len(parts) == 2) != (parts[1] == "MainTheorems"):
            problems.append(f"{module} belongs to no directory of LAYERS")
            continue
        for target in sorted(targets):
            library, *path = target.split(".")
            if library in VENDORED:
                vendored_use.add(module)
            elif not path or path[0] not in [parts[1], *LAYERS[parts[1]]]:
                problems.append(f"{module} imports {target}")
    problems += [f"{module} imports vendored code" for module in sorted(vendored_use - VENDORED_USE)]
    problems += [f"VENDORED_USE: {module} imports no vendored code" for module in sorted(VENDORED_USE - vendored_use)]
    if problems:
        raise SystemExit("Import rules violated:\n" + "\n".join(problems))
    return sum(module.startswith("KahlerExtension.") for module in imports)


def check_sources():
    """Catch placeholders even in a file omitted from the root import."""
    mathlib = set()
    names = []
    imports = {}
    sources = [(ROOT, ROOT / "KahlerExtension.lean")]
    sources += [(ROOT, path) for path in sorted((ROOT / "KahlerExtension").rglob("*.lean"))]
    sources += [(VENDOR, path) for library in VENDORED for path in sorted((VENDOR / library).rglob("*.lean"))]
    for base, path in sources:
        module = ".".join(path.relative_to(base).with_suffix("").parts)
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
            if base == ROOT and INNER_NAMESPACE.match(line):
                raise SystemExit(f"{path.relative_to(ROOT)}: write names in full instead of {line!r}")
            if base == ROOT and (match := DECLARATION.match(line)):
                names.append("KahlerExtension." + match[1])
    pending = ["KahlerExtension"]
    reached = set()
    while pending:
        module = pending.pop()
        if module not in reached:
            reached.add(module)
            pending.extend(imports[module])
    if missing := imports.keys() - reached:
        raise SystemExit(f"Modules missing from the import graph of KahlerExtension: {sorted(missing)}")
    if not names or len(names) != len(set(names)):
        raise SystemExit("Empty or ambiguous list of declarations")
    layered = check_layers(imports)
    print(f"Checked the import rules for {layered} modules in {len(LAYERS)} layers; "
          f"{len(VENDORED_USE)} modules import vendored code.")
    return sorted(mathlib), names, set(imports)


def run(*command):
    result = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    print(result.stdout, end="")
    if result.returncode or re.search(r"declaration uses .sorry.", result.stdout):
        raise SystemExit(result.returncode or 1)
    return result.stdout


def check_axioms(names, modules):
    with tempfile.TemporaryDirectory() as directory:
        query = Path(directory) / "Check.lean"
        query.write_text(AUDIT + "".join(f"#print axioms {name}\n" for name in names), encoding="utf-8")
        output = run("lake", "env", "lean", str(query))
    counts = re.findall(r"^KahlerExtension-audit (\S+) (\d+)$", output, re.M)
    if sorted(mod for mod, _ in counts) != sorted(modules):
        raise SystemExit("Incomplete or unexpected project module audit")
    reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output)
    if sorted(name for name, _ in reports) != sorted(names):
        raise SystemExit("Incomplete or unexpected axiom report")
    for name, deps in reports:
        unexpected = {axiom.strip() for axiom in deps.split(",") if axiom.strip()} - ALLOWED
        if unexpected:
            raise SystemExit(f"{name} depends on {sorted(unexpected)}")
    return {library: (len(sizes), sum(sizes)) for library in LIBRARIES
            if (sizes := [int(count) for module, count in counts if module.split(".")[0] == library])}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="Fetch the cache for direct Mathlib imports")
    args = parser.parse_args()
    print(f"Checked {check_public()} files for local paths, addresses and tokens.")
    modules, names, audited_modules = check_sources()
    if args.fetch:
        if not modules:
            raise SystemExit("No Mathlib imports found")
        subprocess.run(["lake", "exe", "cache", "get", *modules], cwd=ROOT, check=True,
                       env={**os.environ, "MATHLIB_NO_CACHE_ON_UPDATE": "1"})
    run("lake", "build", *LIBRARIES)
    totals = check_axioms(names, audited_modules)
    print(f"Audited {len(names)} named declarations of KahlerExtension.")
    for library, (modules_count, count) in totals.items():
        print(f"Audited {count} total declarations in {modules_count} modules of {library}.")
    print(f"Audited {sum(count for _, count in totals.values())} total declarations "
          f"in {len(audited_modules)} modules including the root.")
