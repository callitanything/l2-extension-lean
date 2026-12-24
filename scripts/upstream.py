"""Fetch and compile pinned Lean sources of external libraries.

`vendor/shake.py` uses this module to obtain the complete libraries from which the copies in
`vendor/` at the package root are cut. Only the modules reached from given imports are fetched
and compiled. The Lake configuration of the external projects is never run.

Compiling the complete libraries needs Linux with bubblewrap and unprivileged user namespaces.
In that step the sources are elaborated without network access and with the toolchain and
the packages mounted read-only. The later analysis in `vendor/shake.py` elaborates the same
pinned sources again without the sandbox.
"""

import concurrent.futures as futures
import graphlib
import hashlib
import os
from pathlib import Path
import re
import subprocess
import time
import urllib.request

PINS = {
    "PaperLib": ("google-deepmind/formal-papers", "147a587fa6107c25dde3dc9ec88d9af9872530c8"),
    "TauCeti": ("TauCetiProject/TauCeti", "8da081f38942c3b2b4930ac863f772106d6ef9d8"),
}
# The options that each project sets in its own Lake configuration.
OPTIONS = {
    "PaperLib": ["autoImplicit=false", "relaxedAutoImplicit=false", "maxSynthPendingDepth=3"],
    "TauCeti": [],
}
# The pinned sources import one module per line. The digest of the closure covers the bytes
# of every file, so an import in another form would only make the compilation fail.
IMPORT = re.compile(r"^(?:public +)?(?:meta +)?import +(?:all +)?(\w+(?:\.\w+)*)\b", re.M)


def source_path(module):
    return module.replace(".", "/") + ".lean"


def checked_run(cmd, source=None, cwd=None):
    result = subprocess.run(cmd, input=source, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode or re.search(r"declaration uses .sorry.", result.stdout):
        raise SystemExit(f"Check failed for {cmd[-1]} (exit {result.returncode})\n{result.stdout}")
    return result.stdout


def fetch_cache(modules, project):
    """Download the compiled Mathlib modules for the Lake project in the given directory."""
    subprocess.run(["lake", "exe", "cache", "get", *sorted(modules)], cwd=project, check=True,
                   env={**os.environ, "MATHLIB_NO_CACHE_ON_UPDATE": "1"})


class Upstream:
    """Pinned sources in the directory `sources`, compiled with the toolchain of `project`."""

    def __init__(self, project, sources, pins=PINS, options=OPTIONS):
        self.project, self.sources = Path(project), Path(sources)
        self.pins, self.options = pins, options

    def read(self, module, fetch):
        name = source_path(module)
        path = self.sources / name
        if not path.exists() and fetch:
            repository, commit = self.pins[module.split(".")[0]]
            url = f"https://raw.githubusercontent.com/{repository}/{commit}/{name}"
            for attempt in range(4):
                try:
                    with urllib.request.urlopen(url, timeout=45) as stream:
                        data = stream.read()
                    path.parent.mkdir(exist_ok=True, parents=True)
                    path.write_bytes(data)
                    break
                except OSError:
                    if attempt == 3:
                        raise
                    time.sleep(2 ** attempt)
        if not path.exists():
            raise SystemExit(f"Missing {name}. Run with --fetch to get the pinned files.")
        data = path.read_bytes()
        return module, hashlib.sha256(data).hexdigest(), IMPORT.findall(data.decode())

    def closure(self, imports, digest, fetch=False):
        """The import graph of the pinned modules reached from `imports`.

        `digest` is the SHA-256 of the sorted list of module names and file hashes.
        """
        graph, hashes, mathlib = {}, {}, set()
        todo = {name for name in imports if name.split(".")[0] in self.pins}
        with futures.ThreadPoolExecutor(max_workers=5) as pool:
            while todo:
                current = sorted(todo)
                todo.clear()
                for name, file_hash, found in pool.map(lambda k: self.read(k, fetch), current):
                    hashes[name] = file_hash
                    graph[name] = [dep for dep in found if dep.split(".")[0] in self.pins]
                    todo.update(graph[name])
                    mathlib.update(dep for dep in found if dep.startswith("Mathlib."))
                todo.difference_update(graph)
        entries = "".join(f"{k} {hashes[k]}\n" for k in sorted(hashes))
        actual = hashlib.sha256(entries.encode()).hexdigest()
        if actual != digest:
            raise SystemExit(f"Unexpected set of source files or file contents: digest {actual}")
        print(f"Verified {len(graph)} source hashes", flush=True)
        if fetch:
            fetch_cache(mathlib, self.project)
        return graph

    def compiler(self, output, binds=(), core=None):
        """The sandboxed compiler. `core` is an optional directory with further .olean files."""
        def get(*cmd):
            return subprocess.check_output(cmd, cwd=self.project, text=True).strip()

        # Lake prints resolved paths, also when .lake/packages is a symbolic link.
        packages = (self.project / ".lake/packages").resolve()
        prefix = get("lean", "--print-prefix")
        paths = get("lake", "env", "printenv", "LEAN_PATH").split(":")
        libs = ["/packages/" + str(Path(p).relative_to(packages)) for p in paths
                if Path(p).is_relative_to(packages)]
        lean_path = ":".join(["/output", *(["/core"] if core else []), *libs, "/lean/lib/lean"])
        mounts = ["--ro-bind", core, "/core"] if core else []
        for source, target in binds:
            mounts += ["--ro-bind", source, target]
        return [
            "bwrap", "--unshare-all", "--die-with-parent", "--new-session", "--clearenv",
            "--ro-bind", "/usr", "/usr", "--ro-bind", "/lib", "/lib", "--ro-bind", "/lib64", "/lib64",
            "--ro-bind", prefix, "/lean", "--ro-bind", packages, "/packages",
            "--ro-bind", self.sources, "/sources", *mounts, "--bind", output, "/output",
            "--tmpfs", "/tmp", "--dev", "/dev", "--proc", "/proc", "--chdir", "/sources",
            "--setenv", "LANG", "C.UTF-8", "--setenv", "LEAN_PATH", lean_path,
            "--setenv", "PATH", "/lean/bin:/usr/bin", "--setenv", "HOME", "/tmp",
            "/lean/bin/lean", "-j2",
        ]

    def build(self, graph, output, jobs, compiler=None):
        """Compile the modules of the graph to `output`. Returns the compiler command."""
        base = compiler or self.compiler(output)

        def compile_module(key):
            dest = Path(source_path(key)).with_suffix(".olean")
            (output / dest).parent.mkdir(parents=True, exist_ok=True)
            options = [f"-D{option}" for option in self.options[key.split(".")[0]]]
            checked_run([*base, *options, "-o", Path("/output") / dest, source_path(key)])
            return key

        order = graphlib.TopologicalSorter(graph)
        order.prepare()
        active = set()
        done = 0
        with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            while order.is_active():
                active.update(pool.submit(compile_module, key) for key in order.get_ready())
                ready, active = futures.wait(active, return_when=futures.FIRST_COMPLETED)
                for job in ready:
                    order.done(job.result())
                    done += 1
                    if done % 100 == 0 or done == len(graph):
                        print(f"Compiled {done}/{len(graph)}", flush=True)
        return base
