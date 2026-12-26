"""Vendor the declarations of PaperLib and TauCeti that the main theorems use.

The roots are the modules of the two papers that import PaperLib or TauCeti, directly or
through other modules. The tool starts from every command of the roots, follows the constants
they use, and copies the needed library modules to the output directory with the unused
declarations deleted. Text that is kept is copied byte for byte. Only the import lines are
rewritten where a module was dropped, and a notice of the modification is added at the top.

Run from anywhere:  python3 -I shake.py [--fetch] [--build] [--write] [--check]
Without these options the tool only prints the statistics. It needs the pinned sources, which
--fetch downloads, and the .olean files of the complete libraries, which --build creates.
The roots are compiled against the complete libraries, so the tool does not depend on the
present contents of the output directory. See vendor/README.md at the package root for the
complete procedure.
"""

import argparse
import concurrent.futures as futures
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from libraries import PROJECTS, VENDORED as LIBS  # noqa: E402
from upstream import OPTIONS, PINS, Upstream  # noqa: E402

LEAN = HERE.parents[1]
CHECK = LEAN / ".lake/paperlib-check"
SOURCES = CHECK / "sources"
MATHLIB = LEAN / ".lake/packages/mathlib"
# SHA-256 of the pinned sources that the roots reach, see Upstream.closure. It changes when a
# root imports a library module that no root reached before.
DIGEST = "2e7b401db3e7e3641ed10e7fa2ca2435378a1123c6a4675564a3958ab9909a62"
DIAGNOSTICS = ["diagnostics=true", "diagnostics.threshold=0", "pp.fullNames=true"]
IMPORT = re.compile(r"^(public +)?(meta +)?import +(all +)?(\S+)[^\n]*\n", re.M)
# Commands that only set up the context of later commands.
CONTEXT = {"variable", "open", "universe", "section", "namespace", "end", "include", "omit",
           "set_option", "export", "eoi", "moduleDoc"}


def is_lib(module):
    return module.split(".")[0] in LIBS


def source(module):
    root = SOURCES if is_lib(module) else LEAN if module.split(".")[0] in PROJECTS else MATHLIB
    return root / (module.replace(".", "/") + ".lean")


def header(text):
    """The part of the file with the imports."""
    end = 0
    for m in IMPORT.finditer(text):
        if "/-!" in text[end:m.start()]:
            break
        end = m.end()
    return text[:end]


def project_modules():
    """The modules of the project without the root modules, each with its imports."""
    paths = sorted(p for library in PROJECTS for p in (LEAN / library).rglob("*.lean"))
    return {".".join(p.relative_to(LEAN).with_suffix("").parts):
            [m[4] for m in IMPORT.finditer(header(p.read_text(encoding="utf-8")))] for p in paths}


def find_roots():
    """The project modules that need the libraries, in the order of their imports."""
    graph = project_modules()
    roots = []
    for name in graphlib.TopologicalSorter(graph).static_order():
        if name in graph and any(is_lib(d) or d in roots for d in graph[name]):
            roots.append(name)
    return roots


ROOTS = find_roots()


def get(*cmd):
    return subprocess.check_output(cmd, cwd=LEAN, text=True).strip()


def complete_path(oleans):
    return ":".join([str(oleans / "replay"), str(oleans / "local"), get("lake", "env", "printenv", "LEAN_PATH")])


def complete_sources(fetch):
    """The pinned library sources that the roots reach, and their import graph."""
    libraries = Upstream(LEAN, SOURCES)
    graph = project_modules()
    return libraries, libraries.closure({d for r in ROOTS for d in graph[r]}, DIGEST, fetch)


def build_complete(libraries, graph, oleans, jobs):
    """Compile the complete libraries to oleans/replay."""
    (oleans / "replay").mkdir(parents=True)
    libraries.build(graph, oleans / "replay", jobs)


def build_roots(oleans):
    """Compile the roots against the complete libraries. Returns a digest of the project sources.

    Lean looks for all modules of a library in the first directory of the search path that has
    this library, so oleans/local also has links to the other project modules.
    """
    others = sorted(project_modules().keys() - set(ROOTS))
    digest = hashlib.sha256(get("lean", "--version").encode())
    for name in sorted(ROOTS) + others:
        digest.update(name.encode() + hashlib.sha256(source(name).read_bytes()).digest())
    digest = digest.hexdigest()[:16]
    local, stamp = oleans / "local", oleans / "local/digest"
    if stamp.exists() and stamp.read_text(encoding="utf-8") == digest:
        return digest
    print(f"Compiling {len(ROOTS)} root modules", file=sys.stderr)
    # These modules do not use the output directory.
    subprocess.run(["lake", "build", *others], cwd=LEAN, check=True, stdout=subprocess.DEVNULL)
    shutil.rmtree(local, ignore_errors=True)
    for name in ROOTS + others:
        (local / name.replace(".", "/")).parent.mkdir(parents=True, exist_ok=True)
    for name in others:
        path = name.replace(".", "/")
        for suffix in [".olean", ".olean.server", ".olean.private", ".ir"]:
            compiled = LEAN / ".lake/build/lib/lean" / (path + suffix)
            if compiled.exists():
                (local / (path + suffix)).symlink_to(compiled)
    lean = Path(get("lean", "--print-prefix")) / "bin/lean"
    env = {**os.environ, "LEAN_PATH": complete_path(oleans)}
    for name in ROOTS:
        subprocess.run([lean, "-DautoImplicit=false", "-o", local / (name.replace(".", "/") + ".olean"), source(name)],
                       cwd=LEAN, check=True, env=env)
    stamp.write_text(digest)
    return digest


# --- Analysis -----------------------------------------------------------------------------------

class Analyzer:
    """Runs Analyze.lean on single modules and caches the results by content."""

    def __init__(self, work, oleans):
        self.work, self.project_digest = work, build_roots(oleans)
        work.mkdir(parents=True, exist_ok=True)
        text = (HERE / "Analyze.lean").read_bytes()
        self.key = hashlib.sha256(text).hexdigest()[:16]
        prefix = Path(get("lean", "--print-prefix"))
        # The complete libraries come first: the Lake build directory has the pruned ones.
        self.path = complete_path(oleans)
        self.exe = work / f"analyze-{self.key}"
        if not self.exe.exists():
            c_file = work / f"Analyze-{self.key}.c"
            subprocess.run([prefix / "bin/lean", "-c", c_file, "Analyze.lean"], cwd=HERE, check=True)
            subprocess.run([prefix / "bin/leanc", "-O2", "-rdynamic", "-o", self.exe, c_file,
                            "-lleanshared", f"-Wl,-rpath,{prefix}/lib/lean"], cwd=LEAN, check=True)

    def __call__(self, module):
        path = source(module)
        # The result for a root also depends on the project modules that it imports.
        digest = hashlib.sha256(path.read_bytes()).hexdigest()[:16] if is_lib(module) else self.project_digest
        out = self.work / f"{module}.{digest}.{self.key}.json"
        if not out.exists():
            tmp = out.with_suffix(".tmp")
            options = OPTIONS.get(module.split(".")[0], ["autoImplicit=false"])
            run = subprocess.run(
                [self.exe, module, path, tmp, ",".join(LIBS + ROOTS), *options, *DIAGNOSTICS],
                cwd=path.parent, text=True, capture_output=True,
                env={**os.environ, "LEAN_PATH": self.path})
            if run.returncode:
                errors = json.loads(tmp.read_text(encoding="utf-8"))["errors"][:3] if tmp.exists() else []
                raise SystemExit(f"Analysis of {module} failed\n{run.stdout}{run.stderr}{errors}")
            tmp.rename(out)
        return Module(module, json.loads(out.read_text()), path.read_bytes())


class Module:
    def __init__(self, name, data, text):
        self.name, self.text = name, text
        self.commands, self.consts, self.external = data["commands"], data["consts"], data["external"]
        self.owner = {n: i for i, c in enumerate(self.commands) for n in c["own"]}

    @staticmethod
    def kind(command):
        """Short name of the syntax kind. Commands with an `... in` prefix have the kind `in`."""
        return command["kind"].split(".")[-1]

    def parent(self, name):
        """The declaration that an auxiliary constant such as `f.match_1` belongs to."""
        names = [name]
        private = re.match(r"_private\..*?\.0\.(.*)$", name)
        if private:
            names.append(private[1])
        for n in names:
            while "." in n:
                n = n.rsplit(".", 1)[0]
                if n in self.consts or n in self.external:
                    return n
        return None


# --- Reachability -------------------------------------------------------------------------------

class Closure:
    def __init__(self, analyze, jobs, keep):
        self.analyze, self.jobs, self.keep = analyze, jobs, keep
        self.modules = {}
        self.used = set()       # constants (module, name)
        self.commands = set()   # commands (module, index)
        self.pending = {}       # module -> constants to visit after its analysis
        self.unresolved = set()

    def load(self, names):
        names = sorted(set(names) - set(self.modules))
        with futures.ThreadPoolExecutor(self.jobs) as pool:
            for name, module in zip(names, pool.map(self.analyze, names)):
                self.modules[name] = module

    def run(self):
        self.load(ROOTS)
        self.stack = [("command", m, i) for m in ROOTS for i in range(len(self.modules[m].commands))]
        for module, names in self.keep["decl"].items():
            self.pending.setdefault(module, set()).update(names)
        while self.stack or self.pending or self.context():
            while self.stack:
                kind, module, item = self.stack.pop()
                (self.visit_command if kind == "command" else self.visit_const)(module, item)
            if self.pending:
                pending, self.pending = self.pending, {}
                self.load(pending)
                self.stack += [("const", m, n) for m in sorted(pending) for n in sorted(pending[m])]

    def context(self):
        """Keep the commands that only affect other commands. True if this added something."""
        added = False
        for name in sorted({m for m, _ in self.commands}):
            module = self.modules[name]
            live = module_live(module, {i for m, i in self.commands if m == name})
            for i in sorted(live):
                if (name, i) in self.commands:
                    continue
                command = module.commands[i]
                if command["own"] and module.kind(command) not in CONTEXT:
                    continue
                if module.kind(command) == "attribute":
                    refs = [(self.locate(module, r), r) for r in command["refs"]]
                    if refs and not any(r in self.used for r in refs):
                        continue
                elif module.kind(command) not in CONTEXT:
                    continue
                self.stack.append(("command", name, i))
                added = True
        return added

    @staticmethod
    def locate(module, name):
        return module.external.get(name, module.name)

    def visit_command(self, name, index):
        if (name, index) in self.commands:
            return
        self.commands.add((name, index))
        module = self.modules[name]
        command = module.commands[index]
        for n in command["own"]:
            self.use(module, n)
            for d in module.consts[n]["deps"]:
                self.use(module, d)
        for n in command["refs"] + command["diag"]:
            self.use(module, n)

    def use(self, module, name):
        target = self.locate(module, name)
        if (target, name) in self.used:
            return
        if target in self.modules:
            self.stack.append(("const", target, name))
        else:
            self.pending.setdefault(target, set()).add(name)

    def visit_const(self, target, name):
        if (target, name) in self.used:
            return
        self.used.add((target, name))
        module = self.modules[target]
        info = module.consts.get(name)
        parent = module.parent(name)
        if info is None:
            if parent is None:
                self.unresolved.add((target, name))
            else:
                self.use(module, parent)
            return
        if info["ranged"] or parent is None:
            self.stack.append(("command", target, module.owner[name]))
            return
        # An auxiliary constant. The compiler creates it again when it is needed.
        for d in info["deps"]:
            self.use(module, d)
        if not info["internal"]:
            self.use(module, parent)


def scopes(module):
    """For each command, the indices of the commands that opened the enclosing scopes."""
    stack, result = [], []
    for i, command in enumerate(module.commands):
        delta = command["scopes"] - command["scopesBefore"]
        kind = module.kind(command)
        if kind == "end":
            closed = [stack.pop() for _ in range(min(-delta, len(stack)))]
            result.append(tuple(stack) + tuple(reversed(closed)))
        else:
            result.append(tuple(stack))
            if delta > 0:
                stack += [i] * delta
    return result


DROP_EMPTY = False


def module_live(module, kept):
    """Indices of the commands that stay unless they are unused declarations.

    With --drop-empty-sections, sections and namespaces without a kept declaration are not live.
    """
    if not DROP_EMPTY:
        return set(range(len(module.commands)))
    enclosing = scopes(module)
    content = {i for i in kept if module.kind(module.commands[i]) not in CONTEXT}
    live = {s for i in content for s in enclosing[i]}
    return {i for i in range(len(module.commands))
            if set(enclosing[i]) <= live
            and (module.commands[i]["scopes"] <= module.commands[i]["scopesBefore"] or i in live)}


# --- Output -------------------------------------------------------------------------------------

def prune(module, kept):
    """The text of the module without the other commands."""
    text, commands = module.text, module.commands
    out, pos = [], 0
    for i, command in enumerate(commands):
        if i in kept or command["start"] == command["stop"]:
            continue
        start, stop = command["start"], command["stop"]
        # Line comments directly above a declaration belong to it.
        start = text.rfind(b"\n", 0, start) + 1 if not text[text.rfind(b"\n", 0, start) + 1:start].strip() else start
        while start > pos:
            above = text.rfind(b"\n", 0, start - 1) + 1
            if above < pos or not text[above:start].lstrip().startswith(b"--"):
                break
            start = above
        line_end = text.find(b"\n", stop)
        line_end = len(text) if line_end < 0 else line_end + 1
        rest = text[stop:line_end].strip()
        if not rest or rest.startswith(b"--"):
            stop = line_end
        before = text[pos:start]
        out.append(before)
        # One blank line remains between the neighbours.
        while text[stop:stop + 1] == b"\n":
            stop += 1
        pos = stop
        joined = b"".join(out[-2:])
        if joined.strip():
            while out and out[-1].endswith(b"\n\n\n"):
                out[-1] = out[-1][:-1]
            if out[-1] and not out[-1].endswith(b"\n\n"):
                out[-1] += b"\n"
    out.append(text[pos:])
    return b"".join(out).rstrip(b"\n") + b"\n"


def notice(name, text, original):
    """The text with a statement of its origin, after the upstream copyright header."""
    repository, commit = PINS[name.split(".")[0]]
    change = ("-- Unused declarations were removed and imports adjusted; see vendor/README.md.\n"
              if text != original else "-- The file is unchanged apart from this notice; see vendor/README.md.\n")
    lines = (f"-- {'Modified copy' if text != original else 'Copy'} of {name.replace('.', '/')}.lean from\n"
             f"-- https://github.com/{repository} at commit {commit}.\n" + change)
    head = re.match(r"\s*/-(?!!).*?-/\n", text, re.S)
    end = head.end() if head and "Copyright" in head[0] else 0
    return text[:end] + lines + text[end:]


class Imports:
    """Import graph read from the source headers."""

    def __init__(self):
        self.cache, self.reach = {}, {}

    def of(self, module):
        if module not in self.cache:
            path = source(module)
            self.cache[module] = []
            if path.exists():
                text = path.read_text(encoding="utf-8")
                self.cache[module] = [(m[4], bool(m[1]), bool(m[2]), bool(m[3])) for m in IMPORT.finditer(header(text))]
        return self.cache[module]

    def public(self, module):
        """Modules visible to a module that imports the given one."""
        if module not in self.reach:
            seen, todo = {module}, [module]
            while todo:
                for name, public, meta, _ in self.of(todo.pop()):
                    if public and not meta and name not in seen:
                        seen.add(name)
                        todo.append(name)
            self.reach[module] = seen
        return self.reach[module]


def rewrite_imports(text, name, kept, graph):
    """Replace the imports of dropped modules by the kept modules that they made visible."""
    head = header(text)
    present, extra = {}, {}

    def expand(module, public, seen):
        for dep, dep_public, meta, _ in graph.of(module):
            if not dep_public or meta or dep in seen:
                continue
            seen.add(dep)
            if is_lib(dep) and dep not in kept:
                expand(dep, public, seen)
            else:
                extra[dep] = extra.get(dep, False) or public

    dropped = []
    for dep, public, meta, _ in graph.of(name):
        if is_lib(dep) and dep not in kept:
            dropped.append(dep)
            expand(dep, public, set())
        else:
            present[dep] = present.get(dep, False) or public
    if not dropped:
        return text, []

    def visible(dep, public, others):
        return any((p or not public) and dep in after(m) for m, p in others.items() if m != dep)

    def after(module):
        # Visibility after the pruning is the same as before, by construction.
        return graph.public(module) if not is_lib(module) or module in kept else set()

    extra = {d: p for d, p in extra.items() if not (d in present and (present[d] or not p))}
    for dep in sorted(extra, key=lambda d: (is_lib(d), d)):
        others = {**present, **{d: p for d, p in extra.items() if d != dep}}
        if visible(dep, extra[dep], others):
            del extra[dep]

    def replace(m):
        return "" if m[4] in dropped or (m[4] in extra and m[4] in present) else m[0]

    new_head = IMPORT.sub(replace, head)
    lines = [f"{'public ' if p else ''}import {d}\n" for d, p in sorted(extra.items(), key=lambda x: (not x[1], x[0]))]
    if IMPORT.search(new_head):
        last = list(IMPORT.finditer(new_head))[-1].end()
    else:
        last = re.search(r"^module\n+", new_head, re.M).end()
    new_head = new_head[:last] + "".join(lines) + new_head[last:]
    new_head = re.sub(r"\n{3,}", "\n\n", new_head)
    return new_head + text[len(head):], lines


def read_keep(path):
    keep = {"decl": {}, "module": set()}
    for line in path.read_text(encoding="utf-8").splitlines() if path.exists() else []:
        words = line.split("#")[0].split()
        if not words:
            continue
        if words[0] == "module":
            keep["module"].add(words[1])
        elif words[0] == "decl":
            keep["decl"].setdefault(words[1], set()).add(words[2])
        else:
            raise SystemExit(f"Unknown entry in {path.name}: {line}")
    return keep


def declarations(module, indices):
    return sum(any(module.consts[n]["ranged"] for n in module.commands[i]["own"]) for i in indices)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--fetch", action="store_true", help="download missing pinned sources and Mathlib cache files")
    parser.add_argument("--build", action="store_true", help="first compile the complete libraries")
    parser.add_argument("--oleans", type=Path, default=CHECK,
                        help="directory with replay/ (complete libraries) and local/ (project modules)")
    parser.add_argument("--write", action="store_true", help="replace the pruned sources in the output directory")
    parser.add_argument("--check", action="store_true", help="compare the output directory with the result")
    parser.add_argument("--output", type=Path, default=LEAN / "vendor")
    parser.add_argument("--work", type=Path, default=CHECK.parent / "vendor-shake", help="cache directory")
    parser.add_argument("--keep", type=Path, default=HERE / "keep.txt")
    parser.add_argument("--jobs", type=int, default=5)
    parser.add_argument("--drop-empty-sections", action="store_true",
                        help="also delete sections and namespaces without a kept declaration")
    args = parser.parse_args()
    global DROP_EMPTY
    DROP_EMPTY = args.drop_empty_sections
    keep = read_keep(args.keep)
    graph = Imports()
    oleans = args.oleans.resolve()
    libraries, sources = complete_sources(args.fetch)
    if args.build:
        build_complete(libraries, sources, oleans, args.jobs)
    closure = Closure(Analyzer(args.work.resolve(), oleans), args.jobs, keep)
    closure.run()
    for module, name in sorted(closure.unresolved):
        print(f"warning: no command found for {name} in {module}", file=sys.stderr)

    kept = {m for m, _ in closure.commands if is_lib(m)}
    # Modules that the roots import must exist even if nothing in them is used.
    shells = {d for r in ROOTS for d, *_ in graph.of(r) if is_lib(d)} | keep["module"]
    shells -= kept
    closure.load(shells)
    kept |= shells

    stats = {lib: [0, 0, 0, 0, 0] for lib in LIBS}
    outputs = {}
    for name in sorted(kept):
        module = closure.modules[name]
        indices = {i for m, i in closure.commands if m == name}
        text, added = rewrite_imports(prune(module, indices).decode(), name, kept, graph)
        outputs[name] = notice(name, text, module.text.decode())
        row = stats[name.split(".")[0]]
        for k, v in enumerate([1, declarations(module, indices), declarations(module, range(len(module.commands))),
                               text.count("\n"), module.text.count(b"\n")]):
            row[k] += v
    print("library    modules  declarations kept / in these modules  lines kept / in these modules")
    for lib, row in stats.items():
        print(f"{lib:10} {row[0]:7}  {row[1]:6} / {row[2]:6}  {row[3]:8} / {row[4]:8}")
    print("modules without kept declarations:", ", ".join(sorted(shells)) or "none")
    if args.write:
        for lib in LIBS:
            shutil.rmtree(args.output / lib, ignore_errors=True)
        for name, text in outputs.items():
            path = args.output / (name.replace(".", "/") + ".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
    if args.check:
        present = {".".join(p.relative_to(args.output).with_suffix("").parts): p.read_text(encoding="utf-8")
                   for lib in LIBS for p in sorted((args.output / lib).rglob("*.lean"))}
        different = sorted(n for n in present.keys() | outputs.keys() if present.get(n) != outputs.get(n))
        if different:
            raise SystemExit("The output directory differs in: " + ", ".join(different))
        print("The output directory is up to date.")


if __name__ == "__main__":
    main()
