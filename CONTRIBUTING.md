# Contributing

These are the technical rules for the code. `python3 -I check.py` enforces those marked with †.

## Versions

- Lean and Mathlib are pinned in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. Do not run `lake update` as part of another change.
- Mathlib is the only external dependency. Results from other libraries are included as pruned copies in [vendor](vendor/README.md).

## Structure

- `KahlerExtension/Foundations/` is the general layer. It imports no other directory of the library. †
- Each paper has its own ordered list of layers. The table `LAYERS` in [check.py](check.py) says which directory may import which. An entry can name only earlier entries, so there are no cycles. †
- Only the modules listed in `VENDORED_USE` in `check.py` may import `PaperLib` or `TauCeti`. Other modules use the theorems of these modules. †
- Each library puts the final statements in its own `MainTheorems.lean`.
- Every module of a paper must be reached from its own root module. The union of the roots must also reach every vendored module. †

## Declarations and comments

- Write full declaration names, such as `theorem IsPSHOn.add`, inside the namespace of the library (`KahlerExtension` or `OTConverse`). Do not open inner `namespace` blocks. †
- Give every public declaration a docstring that states its mathematical content. † The linter checks for a docstring. Its accuracy requires a separate reading.
- In module documentation, explain what a caller can use and which hypotheses are needed. When a theorem bundles equivalent conditions, give frequently used implications names that work with dot notation, such as `ExtendsWeightedLines.hasOT`.
- Write complete Lean examples in top-level `lean` fences in the package Markdown files. Include the imports in each block. The checker compiles the examples independently. †
- Write comments and documents in English.
- Refer to the manuscript by the printed numbers of its statements and equations.
- Do not refer to anything outside this repository except public sources. [scripts/check_public.py](scripts/check_public.py) rejects absolute local paths, e-mail addresses and access tokens. †

## Proofs

- Do not use `sorry`, `admit`, `native_decide`, additional axioms or options that skip the kernel. The only axioms allowed are `propext`, `Classical.choice` and `Quot.sound`. †
- If a theorem depends on a result that is not proved here, state that result as an explicit hypothesis and say in the docstring that the theorem is conditional.
- When a statement corresponds to a printed one, compare the hypotheses, the constants and the order of the quantifiers. The proof may differ from the printed proof. Record the correspondence in [FORMALIZATION.md](FORMALIZATION.md) or [OT_CONVERSE.md](OT_CONVERSE.md) for the respective manuscript.

## Checks

```sh
python3 -I check.py --fetch                              # first run
python3 -I check.py                                      # later runs, before every commit
python3 -I check.py --verbose                            # show individual axiom reports
lake env lean scripts/Lint.lean                         # documentation checks after the build
lake env lean KahlerExtension/Cutoffs/CutoffLemma.lean   # a single file
lake env lean OTConverse/MainTheorems.lean
```

Run `lake` and `lean` inside this directory, where `lean-toolchain` applies. Use `python3 -I scripts/check_kernels.py` for a separate check of the proof terms. See [reproducibility](FORMALIZATION.md#reproducibility) for the scope and resource controls.

## Vendored code

Do not edit the `.lean` files in `vendor/`. If a module needs another result from PaperLib or TauCeti, import it there, add the module to `VENDORED_USE` if necessary, and regenerate the files with `scripts/vendor/shake.py`. [vendor/README.md](vendor/README.md) describes the steps. `python3 -I scripts/vendor/shake.py --check` compares the files with the result of the tool. It needs the complete upstream libraries and is not part of `check.py`.

## Sharing results

The shared results retain their published module paths and declaration names. This keeps existing imports valid. The shared layer consists of `KahlerExtension.Foundations`, `KahlerExtension.OhsawaTakegoshi` and the general modules in `SHARED_MODULES` in [check.py](check.py). The checker verifies that every project import of a shared module also belongs to the shared layer. A paper can import another paper's code only through this layer. †

## Adding a paper

- Add its directory, root module, namespace and `MainTheorems.lean`. Register the library in [lakefile.toml](lakefile.toml) and [scripts/libraries.py](scripts/libraries.py).
- Set the import permissions in `LAYERS`. When sharing a result, first check its hypotheses and its dependencies. Share the smallest collection of general modules closed under imports.
- Add a correspondence table, update the index in the README and run the package checks. Include both roots in the verification if a change affects shared results.
