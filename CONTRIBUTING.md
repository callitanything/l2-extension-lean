# Contributing

These are the technical rules for the code. `python3 -I check.py` enforces those marked with †.

## Versions

- Lean and Mathlib are pinned in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. Do not run `lake update` as part of another change.
- Mathlib is the only external dependency. Results from other libraries are included as pruned copies in [vendor](vendor/README.md).

## Structure

- `KahlerExtension/Foundations/` is the general layer. It imports no other directory of the library. †
- The other directories follow the sections of the manuscript. The table `LAYERS` in [check.py](check.py) says which directory may import which. An entry can name only earlier entries, so there are no cycles. †
- Only the modules listed in `VENDORED_USE` in `check.py` may import `PaperLib` or `TauCeti`. Other modules use the theorems of these modules. †
- The final statements are in `KahlerExtension/MainTheorems.lean`.
- Every module must be reached from the root module `KahlerExtension.lean`. †

## Declarations and comments

- Write full declaration names, such as `theorem IsPSHOn.add`, inside `namespace KahlerExtension`. Do not open inner `namespace` blocks. †
- Give every public declaration a docstring that states its mathematical content.
- Write comments and documents in English.
- Refer to the manuscript by the printed numbers of its statements and equations.
- Do not refer to anything outside this repository except public sources. [scripts/check_public.py](scripts/check_public.py) rejects absolute local paths, e-mail addresses and access tokens. †

## Proofs

- Do not use `sorry`, `admit`, `native_decide`, additional axioms or options that skip the kernel. The only axioms allowed are `propext`, `Classical.choice` and `Quot.sound`. †
- If a theorem depends on a result that is not proved here, state that result as an explicit hypothesis and say in the docstring that the theorem is conditional.
- When a statement corresponds to a printed one, compare the hypotheses, the constants and the order of the quantifiers. The proof may differ from the printed proof. Record the correspondence in [FORMALIZATION.md](FORMALIZATION.md).

## Checks

```sh
python3 -I check.py --fetch                              # first run
python3 -I check.py                                      # later runs, before every commit
lake env lean KahlerExtension/Cutoffs/CutoffLemma.lean   # a single file
```

Run `lake` and `lean` inside this directory, where `lean-toolchain` applies.

## Vendored code

Do not edit the `.lean` files in `vendor/`. If a module needs another result from PaperLib or TauCeti, import it there, add the module to `VENDORED_USE` if necessary, and regenerate the files with `scripts/vendor/shake.py`. [vendor/README.md](vendor/README.md) describes the steps. `python3 -I scripts/vendor/shake.py --check` compares the files with the result of the tool. It needs the complete upstream libraries and is not part of `check.py`.

## Adding a paper

The intended structure for a further paper is as follows. The repository has one paper at present, so `check.py` and `lakefile.toml` have to be extended when the second one is added.

- Each paper has its own library directory beside `KahlerExtension/`, with its own root module and its own `MainTheorems.lean`.
- The library of a paper imports the general layer `Foundations` and the vendored code only. It does not import the section directories of another paper.
- A result moves to the general layer when a second paper needs it.
- `Foundations` is currently inside `KahlerExtension/`. It can become a library of its own when a second paper uses it.
