"""Check the compiled libraries again with two kernels.

check.py reads the axioms that Lean recorded when it compiled each module. This script does
not rely on that record. It checks the proof terms again:

1. `leanchecker` replays the modules of both papers and their vendored dependencies in the
   Lean kernel.
2. `leanexport` writes out every declaration of the combined environment, which
   includes the part of Mathlib that it imports, and `nanoda_bin`, a kernel implemented
   independently in Rust, checks all of them. Only the axioms propext, Classical.choice and
   Quot.sound are permitted; a declaration that uses another one is an error.

The three programs come with the Lean toolchain. Run after the build:
python3 -I check_kernels.py [--threads N] [--batch N] [--libraries NAME ...]. The export is several gigabytes and is passed
through a pipe, not written to disk. On a 16-core machine with 19 GB of memory the first
step takes about 70 minutes with the default batch size and the second about five minutes.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from libraries import LIBRARIES, PROJECTS  # noqa: E402

AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def modules(libraries):
    """The modules of the selected libraries except their roots, from the source files."""
    found = []
    for library in libraries:
        base = ROOT if library in PROJECTS else ROOT / "vendor"
        # leanchecker reads a name as a prefix, so the root module would select every module.
        found += [".".join(path.relative_to(base).with_suffix("").parts)
                  for path in sorted((base / library).rglob("*.lean"))]
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--threads", type=int, default=os.cpu_count() or 1, help="workers of nanoda_bin")
    parser.add_argument("--libraries", nargs="+", default=LIBRARIES, choices=LIBRARIES,
                        help="libraries whose modules leanchecker replays (default: all)")
    parser.add_argument("--batch", type=int, default=6,
                        help="modules per run of leanchecker; each module needs up to 2 GB of memory")
    args = parser.parse_args()
    subprocess.run(["lake", "build"], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)

    names = modules(args.libraries)
    for start in range(0, len(names), args.batch):
        batch = names[start:start + args.batch]
        if subprocess.run(["lake", "env", "leanchecker", *batch], cwd=ROOT).returncode:
            # A batch can exceed the memory. A module that fails alone is an error.
            for name in batch:
                subprocess.run(["lake", "env", "leanchecker", name], cwd=ROOT, check=True)
    print(f"leanchecker replayed {len(names)} modules in the Lean kernel.", flush=True)

    with tempfile.TemporaryDirectory() as directory:
        config = Path(directory) / "nanoda.json"
        config.write_text(json.dumps({
            "use_stdin": True, "num_threads": args.threads, "permitted_axioms": AXIOMS,
            # Other axioms of the environment are left out, so that using one is an error.
            "unpermitted_axiom_hard_error": False, "nat_extension": True, "string_extension": True,
            "print_success_message": True}), encoding="utf-8")
        export = subprocess.Popen(["lake", "env", "leanexport", *PROJECTS], cwd=ROOT, stdout=subprocess.PIPE)
        check = subprocess.run(["lake", "env", "nanoda_bin", str(config)], cwd=ROOT, stdin=export.stdout,
                               capture_output=True, text=True)
        export.stdout.close()
        if export.wait() or check.returncode:
            raise SystemExit(f"The external kernel check failed.\n{check.stdout}{check.stderr}")
    summary = [line for line in check.stdout.splitlines() if line.startswith("Checked")]
    if not summary or "no typechecker errors" not in summary[0]:
        raise SystemExit(f"Unexpected output of nanoda_bin:\n{check.stdout}{check.stderr}")
    print("nanoda_bin: " + summary[0].split(",")[0] + ".")


if __name__ == "__main__":
    main()
