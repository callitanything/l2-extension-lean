"""Check that no file contains something specific to one machine or one person.

The scan covers every tracked file, including comments, and new files that Git does not ignore.
It rejects absolute local paths, e-mail addresses, access tokens and files that are not UTF-8
text. In the project sources it also rejects the words that mark an unfinished proof.

Run from anywhere: python3 -I check_public.py. The check.py of the package calls it as well.
"""

from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SKIPPED = {".git", ".lake", "__pycache__"}
# Placeholders for proofs and ways around the kernel. In the project sources they are not
# allowed in comments either.
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|native_decide|skipKernelTC|addDeclWithoutChecking)\b")
EMAIL = re.compile(r"[\w.+-]+@[\w-]+(?:\.[\w-]+)*\.[A-Za-z]{2,}")
# One-character classes keep these patterns from matching their own source text.
PATTERNS = {
    "absolute local path": re.compile(
        r"(?<![\w.])[/](?:home|Users|root|tmp)[/]\w|(?<![\w.])[/]mnt[/][a-z][/]|\b[A-Z]:[\\]Users\b"),
    "access token": re.compile(r"\bgh[pousr][_][A-Za-z0-9]{20,}|\bgithub[_]pat[_]\w{20,}|\bsk[-][A-Za-z0-9_-]{20,}"),
}


def files():
    """The files of the package, relative to its root."""
    command = ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"]
    try:
        result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
        names = result.stdout.split("\0") if result.returncode == 0 else []
    except FileNotFoundError:
        names = []
    found = sorted({Path(name) for name in names if name and (ROOT / name).is_file()})
    # A copy without its own Git data can lie inside another repository that ignores it.
    if Path("lakefile.toml") not in found:
        found = sorted(path.relative_to(ROOT) for path in ROOT.rglob("*")
                       if path.is_file() and not SKIPPED & set(path.relative_to(ROOT).parts))
    return found


def upstream_notice(path, text):
    """The end of the upstream licence text or copyright header, where addresses are allowed."""
    if path.parts[0] != "vendor":
        return 0
    if path.name.startswith("LICENSE"):
        return len(text)
    header = re.match(r"\s*/-(?!!).*?-/", text, re.S)
    return header.end() if header and "Copyright" in header[0] else 0


def problems(path, text):
    """The findings in one file, as (position, description) pairs."""
    found = [(m.start(), name) for name, pattern in PATTERNS.items() for m in pattern.finditer(text)]
    notice = upstream_notice(path, text)
    found += [(m.start(), "e-mail address") for m in EMAIL.finditer(text) if m.start() >= notice]
    # The upstream comments use these words, so check.py scans only the code of vendored files.
    if path.suffix == ".lean" and path.parts[0] != "vendor":
        found += [(m.start(), "proof placeholder") for m in FORBIDDEN.finditer(text)]
    return found


def check():
    """Raise SystemExit with the list of findings, or return the number of files."""
    report = {}
    paths = files()
    for path in paths:
        try:
            text = (ROOT / path).read_text(encoding="utf-8")
        except UnicodeDecodeError:
            report[f"{path}: not a UTF-8 text file"] = None
            continue
        for start, name in sorted(problems(path, text)):
            number = text.count("\n", 0, start) + 1
            line = text.splitlines()[number - 1].strip()
            report[f"{path}:{number}: {name}: {line[:160]}"] = None
    if report:
        raise SystemExit("Not suitable for a public repository:\n" + "\n".join(report))
    return len(paths)


if __name__ == "__main__":
    print(f"Checked {check()} files for local paths, addresses and tokens.")
