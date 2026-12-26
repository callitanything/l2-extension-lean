"""Check the compiled libraries again with two kernels.

check.py reads the axioms that Lean recorded when it compiled each module. This script does
not rely on that record. It checks the proof terms again:

1. `leanchecker` replays the modules of both papers and their vendored dependencies in the
   Lean kernel.
2. `leanexport` writes out every declaration of the combined environment, which
   includes the part of Mathlib that it imports, and `nanoda_bin`, a kernel implemented
   independently in Rust, checks all of them. Only the axioms propext, Classical.choice and
   Quot.sound are permitted; a declaration that uses another one is an error.

The three programs come with the pinned Lean toolchain. The export passes
through a pipe. By default leanchecker handles one library at a time in a
single worker. Use --jobs to replay several libraries concurrently. The
independent kernel always checks the entire imported environment.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from libraries import AXIOMS, LIBRARIES, PROJECTS  # noqa: E402


def modules(libraries):
    """The modules of the selected libraries except their roots, from the source files."""
    found = []
    for library in libraries:
        base = ROOT if library in PROJECTS else ROOT / "vendor"
        # leanchecker reads a name as a prefix, so the root module would select every module.
        found += [".".join(path.relative_to(base).with_suffix("").parts)
                  for path in sorted((base / library).rglob("*.lean"))]
    return found


def positive_int(value):
    """Reject nonpositive counts, which could silently skip all replay batches."""
    n = int(value)
    if n < 1:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return n


def replay(library, batch):
    """Check the requested modules and verify coverage from leanchecker's own report."""
    names = modules([library])
    if not names:
        raise SystemExit(f"No modules found for {library}")
    # Each target triggers a scan of the search path. Passing a prefix scans it
    # once for the whole library. One Lean worker keeps memory bounded even if
    # the prefix covers hundreds of modules.
    if batch is None:
        groups = [[library]]
        if library in PROJECTS:
            names.append(library)
    else:
        groups = [names[i:i + batch] for i in range(0, len(names), batch)]
    print(f"Replaying {len(names)} modules of {library}.", flush=True)
    checked = set()
    for group in groups:
        result = subprocess.run(["lake", "env", "leanchecker", "--verbose", *group], cwd=ROOT,
                                env={**os.environ, "LEAN_NUM_THREADS": "1"},
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if result.returncode:
            raise SystemExit(f"Lean kernel replay failed for {library}.\n{result.stdout}")
        for line in result.stdout.splitlines():
            if line.startswith("replaying "):
                checked.add(line.removeprefix("replaying "))
    if missing := set(names) - checked:
        raise SystemExit(f"Missing replay reports for {sorted(missing)}")
    print(f"Verified replay of {len(names)} modules of {library}.", flush=True)
    return len(names)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--threads", type=positive_int, default=os.cpu_count() or 1,
                        help="workers of nanoda_bin")
    parser.add_argument("--libraries", nargs="+", default=LIBRARIES, choices=LIBRARIES,
                        help="libraries whose modules leanchecker replays (default: all)")
    parser.add_argument("--jobs", type=positive_int, default=1,
                        help="libraries to replay concurrently (default: 1)")
    parser.add_argument("--batch", type=positive_int,
                        help="replay non-root modules in batches of N names instead of one library per run")
    args = parser.parse_args()
    subprocess.run(["lake", "build", *LIBRARIES], cwd=ROOT, check=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        sizes = pool.map(lambda lib: replay(lib, args.batch), dict.fromkeys(args.libraries))
        total = sum(sizes)
    print(f"leanchecker replayed {total} modules in the Lean kernel.", flush=True)

    print("Checking the combined export with nanoda_bin.", flush=True)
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
