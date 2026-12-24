# L² extension in Lean

This repository contains Lean 4 formalizations of L² extension theorems for holomorphic functions. At present it covers one manuscript:

- R. Adachi, *L² Extension of Holomorphic Functions on Bounded Complete Kähler Domains*, 2026. [hexagon:2612.07121v1](https://hexagonmath.org/2612.07121v1).

The repository is at <https://github.com/callitanything/l2-extension-lean>.

## What is formalized

Let $D$ be a bounded domain in a finite-dimensional complex inner product space that carries a complete Kähler form. $D$ need not be pseudoconvex. The following results of the manuscript are proved under its hypotheses.

- **Theorem 1.1.** Let $H$ be a complex affine subspace of codimension $k$ and let $\varphi$ be a plurisubharmonic function on $D$. Every holomorphic function $f$ on $D\cap H$ with $`\int_{D\cap H}\lvert f\rvert^2e^{-\varphi}<\infty`$ extends to a holomorphic function $F$ on $D$ with

  ```math
  \int_D\lvert F\rvert^2e^{-\varphi}\le C\int_{D\cap H}\lvert f\rvert^2e^{-\varphi},\qquad C=\bigl(\max(1,\mathrm{diam}\,D)^2\cdot 16\pi\bigr)^k .
  ```

  The constant bounds squared norms. The weight may take the value $-\infty$, and there is no restriction on the dimension.
- **Theorem 1.2.** In dimension at least two there is a pseudoconvex domain $G$ with $D\subseteq G\subseteq\mathrm{int}(\overline D)$ such that $G\setminus D$ is pluripolar, the extension of the Kähler form by zero is a closed positive current on $G$ with plurisubharmonic potentials on balls, and every plurisubharmonic function on $D$ extends to $G$. The domain is unique and does not depend on the form.
- **Corollary 1.3.** In every dimension there is exactly one pseudoconvex domain that contains $D$ and to which every holomorphic function on $D$ extends. $D$ is pseudoconvex exactly when it equals this domain. This domain is the envelope of holomorphy of $D$: every Riemann domain over the ambient space to which all holomorphic functions on $D$ extend maps to it. Here a Riemann domain is a connected topological space with a local homeomorphism to the ambient space.

Two examples satisfy all hypotheses together. The [unit ball](KahlerExtension/Examples/UnitBall.lean) is pseudoconvex, so it is not an example of the case that the theorems are aimed at. The [unit ball without its center](KahlerExtension/Examples/PuncturedBall.lean) satisfies the hypotheses in every dimension at least one. In $`\mathbb C^2`$ it is proved not to be pseudoconvex, and the domain $G$ of Theorem 1.2 is there the unit ball.

The examples section of the manuscript and the sharpness of the constants are not formalized.

The proofs depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. They use Mathlib and parts of two other libraries, which are included in [vendor](vendor/README.md). [FORMALIZATION.md](FORMALIZATION.md) describes the hypotheses, the correspondence with the printed statements, the results taken from the vendored code and the parts that do not need it.

## Public API

`import KahlerExtension` loads the whole library. The final statements are in [KahlerExtension/MainTheorems.lean](KahlerExtension/MainTheorems.lean). The hypotheses are bundled in [`IsBoundedCompleteKahlerDomain D A`](KahlerExtension/Cutoffs/KahlerDomain.lean), where the operator field `A` represents the Kähler form on `D`. The same theorems for a metric model `e : M → E`, with the hypotheses written out, are in the namespace `IsFormDistance`. The constructor `IsBoundedCompleteKahlerDomain.of_isFormDistance` passes from a metric model to the bundled hypotheses.

```lean
import KahlerExtension

open KahlerExtension

-- Theorem 1.1
#check IsBoundedCompleteKahlerDomain.hasExtensionEstimate
-- Theorem 1.2, in dimension at least two: existence of the domain G
#check IsBoundedCompleteKahlerDomain.exists_ambientDomain
-- Theorem 1.2 for the domain of Definition 5.1, with the same clauses
#check IsBoundedCompleteKahlerDomain.ambientRegion_spec
-- Uniqueness of the ambient domain and independence of the form
#check IsBoundedCompleteKahlerDomain.eq_ambientRegion_of_extendsPSH
#check IsBoundedCompleteKahlerDomain.eq_ambientRegion_of_isAmbientPatch
#check IsBoundedCompleteKahlerDomain.ambientRegion_congr
-- Corollary 1.3, in every dimension
#check IsBoundedCompleteKahlerDomain.existsUnique_envelope
#check IsBoundedCompleteKahlerDomain.eq_ambientRegion_of_extendsHolomorphic
#check IsBoundedCompleteKahlerDomain.isPseudoconvex_iff_ambientRegion_eq
-- The domain of Corollary 1.3 is the envelope of holomorphy among Riemann domains
#check IsBoundedCompleteKahlerDomain.ambientRegion_isExtension
#check IsBoundedCompleteKahlerDomain.existsUnique_map_ambientRegion
-- Theorem 1.1 for a metric model
#check IsFormDistance.hasExtensionEstimate
-- The unit ball
#check isBoundedCompleteKahlerDomain_unitBall
#check hasExtensionEstimate_unitBall
-- The unit ball without its center, in ℂ² an instance that is not pseudoconvex
#check isBoundedCompleteKahlerDomain_puncturedBall
#check not_isPseudoconvex_puncturedBall
#check hasExtensionEstimate_puncturedBall
#check ambientRegion_puncturedBall
```

Three conditional forms of Theorem 1.1 take an estimate on pseudoconvex domains as a hypothesis. Their proofs use no vendored code.

- `IsBoundedCompleteKahlerDomain.hasExtensionEstimate_of_bound` is for positive codimension. It takes the extension estimate on bounded pseudoconvex domains with a constant that depends only on the codimension and the diameter, not on the dimension, and that is at least one (`IsOhsawaTakegoshiBound`). The estimate on $D$ has the same constant.
- `IsBoundedCompleteKahlerDomain.hasExtensionEstimate_of_boundedBelowHyperplane` needs the estimate on bounded pseudoconvex domains only for hyperplanes and weights bounded below. The constant $C(d)$ for diameter at most $d$ must be at least one and independent of the dimension and of the lower bound of the weight. The estimate on $D$ in codimension $k$ has the constant $C(\mathrm{diam}(D))^k$.
- `IsBoundedCompleteKahlerDomain.hasExtensionEstimate_of_normalSolver` needs only the solution estimate `HasNormalSolver` in every finite dimension. The constant is that of Theorem 1.1.

## Using the library

The repository `l2-extension-lean` contains the Lake package `l2_extension`. The library to import is `KahlerExtension`. To use it in another Lake project, add the following to the `lakefile.toml` of that project.

```toml
[[require]]
name = "l2_extension"
git = "https://github.com/callitanything/l2-extension-lean"
rev = "<commit>"
```

The project must use the Lean version and the Mathlib revision that are pinned here, see [lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml). The vendored libraries keep the upstream module names `PaperLib.*` and `TauCeti.*`. A project that depends on this package can therefore not depend on the upstream PaperLib or TauCeti packages as well.

## Layout

| Path | Content |
|---|---|
| [KahlerExtension/](KahlerExtension/) | The library for the manuscript named above |
| [KahlerExtension/Foundations/](KahlerExtension/Foundations/) | General results, stated independently of the manuscript: affine sections, currents, Levi forms, plurisubharmonic functions, pseudoconvexity, weak equations and others. It imports no other directory of the library. Comments cite the statements of the manuscript in which the results are used. |
| [KahlerExtension/MainTheorems.lean](KahlerExtension/MainTheorems.lean) | The final statements |
| [KahlerExtension/Examples/](KahlerExtension/Examples/) | The unit ball and the punctured unit ball as instances of the hypotheses, and a criterion for completeness |
| [vendor/](vendor/README.md) | Pruned copies of parts of PaperLib and TauCeti, built as separate libraries |
| [check.py](check.py) | Build, import rules and axiom audit |
| [scripts/](scripts/) | The check for local paths, addresses and access tokens, the check with two kernels, and the tool that generates the vendored files |

The remaining directories of `KahlerExtension/` correspond to parts of the manuscript. [FORMALIZATION.md](FORMALIZATION.md#layout) lists them. [CONTRIBUTING.md](CONTRIBUTING.md) has the rules for the code and explains how a further paper is added.

## Build and check

You need Linux or macOS, [elan](https://github.com/leanprover/elan), Git and Python 3.9 or later. Only the tool that regenerates the vendored files needs Linux with bubblewrap. The versions of Lean (4.37.0) and Mathlib are pinned in [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json).

```sh
python3 -I check.py --fetch   # first run: also downloads the compiled Mathlib modules
python3 -I check.py           # later runs
```

The compiled Mathlib and its dependencies take about 5 GB of disk space, and the build of this project takes 1.3 GB. Once Mathlib is present, the build and the checks take about 3 minutes on a machine with 16 cores.

The script builds all three libraries and scans their sources for placeholders such as `sorry`. It then reports the axioms that Lean records for every declaration, including those of the vendored code, and fails if one is not among the three axioms named under [What is formalized](#what-is-formalized). It does not check the proofs again. `python3 -I scripts/check_kernels.py` does: it replays every module in the Lean kernel with `leanchecker` and checks every declaration, including the imported part of Mathlib, with the independent kernel `nanoda`. This takes much longer and is not part of `check.py`. [FORMALIZATION.md](FORMALIZATION.md#reproducibility) lists the individual checks and the expected numbers. To build without the checks, run `lake exe cache get` and `lake build`.

## Vendored code and licenses

The repository is licensed under [Apache-2.0](LICENSE). The files in `vendor/PaperLib` and `vendor/TauCeti` are copies, most of them modified, of parts of [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) and [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti), both under Apache-2.0. [vendor/README.md](vendor/README.md) records the upstream commits and the modifications. The license files are [LICENSE-PaperLib](vendor/LICENSE-PaperLib) and [LICENSE-TauCeti](vendor/LICENSE-TauCeti).

## How to cite

Please cite the manuscript and this repository, with the commit that you used.

- R. Adachi, *L² Extension of Holomorphic Functions on Bounded Complete Kähler Domains*, 2026. [hexagon:2612.07121v1](https://hexagonmath.org/2612.07121v1).
- <https://github.com/callitanything/l2-extension-lean>

## Authorship and AI disclosure

The Lean files of this project were written with GPT-6.3 Astra (OpenAI), Claude Fable 5.2 and Claude Opus 5.6 (Anthropic). The author directed the work. The proofs are checked by `lake build`. [check.py](check.py) audits the axioms, and [check_kernels.py](scripts/check_kernels.py) checks the proofs again with two kernels. An AI reviewer that had not written the proofs compared the statements and docstrings of the library with the manuscript. No human expert has reviewed the formalization.
