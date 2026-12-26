# Vendored parts of PaperLib and TauCeti

This directory contains the parts of two external Lean libraries that the proofs of the main theorems use. The files are pruned copies. They build with the Mathlib version pinned in this project and have no other dependency. The code written for this project is in `KahlerExtension/` and `OTConverse/`.

| Library | Upstream repository | Commit | License |
|---|---|---|---|
| `PaperLib` | [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) | `147a587fa6107c25dde3dc9ec88d9af9872530c8` | Apache-2.0, [LICENSE-PaperLib](LICENSE-PaperLib) |
| `TauCeti` | [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) | `8da081f38942c3b2b4930ac863f772106d6ef9d8` | Apache-2.0, [LICENSE-TauCeti](LICENSE-TauCeti) |

Neither upstream commit has a `NOTICE` file, and the two license files are the upstream files. Copyright headers are kept as they are upstream. Most PaperLib files have none. Some upstream files adapt code from further projects; the attributions in their headers and docstrings are kept.

The libraries keep the upstream module names `PaperLib.*` and `TauCeti.*`. A project that depends on this package can therefore not depend on the upstream packages as well.

## Changes from upstream

Every `.lean` file here differs from the upstream file with the same path at most as follows.

- Declarations that this project does not need were deleted, with their doc comments, attributes and the line comments directly above them. One `example` was deleted as well.
- Modules without a needed declaration were left out. An `import` of such a module was replaced by imports of the modules that it made visible.
- Runs of blank lines at the deletions were shortened.
- A three-line comment at the top, after the copyright header if there is one, names the upstream file and commit. It says whether the file was modified. 17 of the 167 files are unchanged apart from this comment.

The remaining text is unchanged, including module names, namespaces, `variable` and `open` commands and sections that are now empty. Module docstrings can therefore mention declarations that are not here.

Manual modifications: none.

| Library | Modules | Declarations kept, of those in these modules | Lines kept, of those in these modules |
|---|---|---|---|
| `PaperLib` | 25 | 434 of 796 | 12,551 of 19,015 |
| `TauCeti` | 142 | 577 of 3,181 | 23,308 of 57,531 |

## Build

From the parent directory:

```sh
lake build PaperLib TauCeti
```

`lake build KahlerExtension` builds them as well, because `KahlerExtension` imports every module here. `python3 -I check.py` scans their code for placeholders and checks the axioms of all their declarations.

[lakefile.toml](../lakefile.toml) sets the options of the upstream projects for each library. `autoImplicit = true` for `TauCeti` is Lean's default and overrides the option of this package.

## Regenerating the files

Do not edit the files by hand. [`scripts/vendor/shake.py`](../scripts/vendor/shake.py) writes them. The roots are the modules of `KahlerExtension` or `OTConverse` that import `PaperLib` or `TauCeti`, directly or through other modules. The script finds them from the imports. Run from the root of this repository:

```sh
python3 -I scripts/vendor/shake.py --fetch --build --write   # writes vendor/{PaperLib,TauCeti}
python3 -I scripts/vendor/shake.py --check                   # compares vendor/ with the result
```

- `--fetch` downloads the pinned upstream sources that the roots reach (1322 modules) to `.lake/paperlib-check/sources`, and the compiled Mathlib modules that they import.
- `--build` compiles these sources to `.lake/paperlib-check/replay`. It is needed only once and stops if that directory exists. It needs Linux with bubblewrap and unprivileged user namespaces.
- Every run compiles the roots against the complete libraries to `.lake/paperlib-check/local` if a source file of either project changed.

The upstream commits are `PINS` in [`scripts/upstream.py`](../scripts/upstream.py). `DIGEST` in `shake.py` fixes the set and the content of the upstream files. If a root imports a further library module, the script stops and prints the new digest. Check that only the imports changed, then update `DIGEST`.

`Analyze.lean` elaborates each needed file against the complete libraries. It records, for each command, the source range, the constants it introduces and the constants it uses: those in types and proof terms, the identifiers in the source, the notation, and the lemmas used by `simp` and `dsimp`. `shake.py` keeps the declarations that can be reached from the roots. `keep.txt` lists declarations and modules to keep in addition. It has no entries at present.
