# A Converse to the Ohsawa–Takegoshi Extension Theorem for Bounded Domains

[OTConverse.lean](OTConverse.lean) imports all the results. The namespace is `OTConverse`. The main statements are in [MainTheorems](OTConverse/MainTheorems.lean). Numbers in this note refer to the manuscript with the converse, bounded weights and separation as Theorems 1.3, 1.4 and 1.5, respectively.

## Statements

The first two theorems work in any complex inner product space `E : Type` of finite dimension at least two, with its Borel measurable space. `IsBoundedDomain D` means that $D$ is open, connected, nonempty and bounded. The third theorem constructs an example in `EuclideanSpace ℂ (Fin n)` for each $n\ge 2$.

Theorems 1.3 and 1.4 each return `List.TFAE` in the order printed in the manuscript, together with a further conclusion about the envelope. Use the named implications below when you need only one direction. For example, the two line tests give the following estimates with explicit constants.

```lean
import OTConverse.Weights.Equivalence

open OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] {D : Set E}

example (hD : IsBoundedDomain D) (hl : ExtendsWeightedLines D) : HasOT otConstant D :=
  hl.hasOT hD isOTConstant_otConstant

example (hD : IsBoundedDomain D) (hl : ExtendsLines D (fun _ => 0)) :
    HasBoundedOT otConstant D :=
  hl.hasBoundedOT hD isOTConstant_otConstant
```

The dimension restriction enters when one deduces the line tests from estimates in positive codimension. The two implications above do not need it.

## Using the results

| Given | Goal | Declaration |
|---|---|---|
| Estimates for all weights | Qualitative line extension for all weights | `HasOT.lines` |
| Estimates for bounded-above weights | Unweighted line extension | `HasBoundedOT.lines` |
| Unweighted line extension | The envelope and its presentation | `envelope_of_lines` |
| A presentation and extension of all weights | Estimates for all weights | `Presentation.hasOT` |
| A presentation alone | Estimates for bounded-above weights | `Presentation.hasBoundedOT` |
| One weight extended to the ambient domain of a presentation | Estimates for that weight | `Presentation.transfer` |
| A presentation by the envelope and one weight that fails to extend | Separation of the two properties | `Presentation.separates_of_nonextension` |

### One weight

Assume the unweighted line test and fix a plurisubharmonic weight. The point bound may depend on that weight. Given such a bound, `HasPointEstimate.lines` yields qualitative extension for the same weight. Conversely, a single datum with no holomorphic extension rules out a uniform point estimate.

```lean
import OTConverse.Weights.Equivalence

open Module KahlerExtension OTConverse

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} {φ : E → EReal} (hD : IsBoundedDomain D) (hd : 2 ≤ finrank ℂ E)
    (hl : ExtendsLines D (fun _ => 0)) (hp : IsPSHOn φ D)
    (hbad : ¬ ExtendsLines D φ) : ¬ HasPointEstimate D φ :=
  fun hpoint => hbad (hpoint.lines hD hd hl hp)
```

For the full estimate use `HasPointEstimate.hasOTAt` or `ExtendsLines.hasOTAt`. For just the extension of the weight use `HasPointEstimate.extend_weight` or `ExtendsLines.extend_weight`. Going from the estimate to the tests uses `HasOTAt.points` and `HasOTAt.lines`.

### Imports for specific tasks

Each listed module can be imported directly. Use `import OTConverse` to obtain all the results.

| Task | Module under `OTConverse.` | Entry points |
|---|---|---|
| State the properties without importing their proofs | [Basic.Properties](OTConverse/Basic/Properties.lean) | `HasOTAt`, `ExtendsLines`, `Presentation` |
| Work with a Mathlib affine subspace | [Basic.Coordinates](OTConverse/Basic/Coordinates.lean) | `range_sectionMap_direction`, `HasOTAt.affine` |
| Use an explicit constant | [Basic.Constant](OTConverse/Basic/Constant.lean) | `otConstant`, `isOTConstant_otConstant` |
| Detect polar sets by continuation from a patch | [Plane.Obstruction](OTConverse/Plane/Obstruction.lean) | `polar_of_continuation` |
| Map a Riemann domain to a schlicht envelope | [Envelope.Universal](OTConverse/Envelope/Universal.lean) | `IsEnvelope.existsUnique_map` |
| Transfer an estimate with its original constant | [Sections.Transfer](OTConverse/Sections/Transfer.lean) | `Presentation.transfer` |
| Extend a weight using a local upper bound or a majorant | [Weights.Removal](OTConverse/Weights/Removal.lean) | `LineDefects.extend_psh`, `LineDefects.extend_psh_of_le` |
| Extend a weight when functions of finite weighted norm continue | [Weights.Continuation](OTConverse/Weights/Continuation.lean) | `HasPointEstimate.extend_weight_of_continuation`, `ExtendsWeightedL2.extend_weight_plane` |
| Pass between tests, envelopes and estimates | [Weights.Equivalence](OTConverse/Weights/Equivalence.lean) | `oneWeight` and its named implications |
| Apply the separation criterion to another example | [Separation.Criterion](OTConverse/Separation/Criterion.lean) | `Presentation.separates_of_nonextension`, `PolarBump.separates` |
| Extract the example with its normalization | [Separation.Construction](OTConverse/Separation/Construction.lean) | `exists_normalized_polar_bump` |

### The example in Theorem 1.5

The theorem `separation` supplies all the stated conclusions at once. The normalized construction additionally gives `1 ≤ u 0` and `u z = 0` for `2 ≤ ‖z‖`. To use those values, obtain a proof of [`PolarBump A u`](OTConverse/Separation/Bump.lean). Its fields include `compact`, `polar`, `psh`, `smooth`, `one_le` and `vanishes`.

```lean
import OTConverse.Separation.Construction

open OTConverse

example (n : ℕ) (hn : 2 ≤ n) :
    let E := EuclideanSpace ℂ (Fin n)
    ∃ (A : Set E) (u : E → ℝ), PolarBump A u ∧ 0 < u 0 ∧
      ∀ z : E, 2 ≤ ‖z‖ → u z = 0 := by
  obtain ⟨A, u, h⟩ := exists_normalized_polar_bump n hn
  exact ⟨A, u, h, zero_lt_one.trans_le h.one_le, h.vanishes⟩
```

## Quantifiers and conventions

- [Properties](OTConverse/Basic/Properties.lean) gives the definitions. A section has coordinates $z\mapsto a+Lz$ with $L$ a complex linear isometry. [Coordinates](OTConverse/Basic/Coordinates.lean) proves both directions of this parametrization (`affine_range` and `exists_sectionMap`), including the line case `exists_line_sectionMap`. The theorem `HasOTAt.affine` applies the estimate to a Mathlib `AffineSubspace` using its direction subspace.
- The condition on the codimension is $k>0$ and $\dim S+k=\dim E$, where $S$ is the model space of the section. The [measure](KahlerExtension/Foundations/AffineSection/Volume.lean) is Lebesgue measure of the underlying real inner product space. `complexVolume_preserving` gives invariance under a change of orthonormal coordinates and `complexVolume_point` gives unit mass in dimension zero. Holomorphic functions are total functions with `DifferentiableOn ℂ` on the given open set. Agreement is required on the full intersection, including every component.
- The [estimate](KahlerExtension/Foundations/ExtensionEstimate.lean) bounds the weighted **squared** norm. The constant is fixed before the domain, section, weight and datum are tested. `IsOTConstant C` requires monotonicity in the positive diameter bound and the estimate on all bounded pseudoconvex domains of diameter at most that bound, simultaneously in all dimensions. There is no lower bound of one in this predicate. [Constant](OTConverse/Basic/Constant.lean) proves `isOTConstant_otConstant` with

  $$
  C(k,d)=(16\pi\max(1,d)^2)^k.
  $$

  Each implication holds for every admissible choice. In particular, `isOTConstant_otConstant` discharges the constant hypothesis. The proof uses the regular hyperplane estimate and reduction in codimension from `KahlerExtension.OhsawaTakegoshi`.
- [Plurisubharmonicity](KahlerExtension/Foundations/Plurisubharmonic/PSH.lean) uses upper semicontinuity, the exclusion of $+\infty$ and the circular submean inequality, expressed using the nonnegative deficit from a real upper bound. [Pseudoconvexity](KahlerExtension/Foundations/Pseudoconvex/Basic.lean) uses a continuous real-valued plurisubharmonic exhaustion with compact sublevel sets. [Polarity](OTConverse/Plane/Polar.lean) requires local poles on connected open neighborhoods and a finite value of the pole function somewhere in each neighborhood. It works with the local definition of Section 2.1. `IsPolar.global_of_sdiff` passes to a global pole function for relatively closed sets in an open planar set.
- The Lean convention permits a component on which the weight is identically $-\infty$. The integrand is zero at zeros of the function even there. Finite weighted norm forces zero data on such a component. On a domain the only extra weight is the constant $-\infty$, which extends by itself. [Implications](OTConverse/Basic/Implications.lean) and [Conventions](OTConverse/Basic/Conventions.lean) prove the equivalences for the convention excluding that weight on the ambient domain. The equivalences are `hasOT_iff_nontrivial`, `hasBoundedOT_iff_nontrivial`, `extendsWeightedLines_iff_nontrivial`, `extendsPSH_iff_nontrivial_both` and `isOTConstant_iff_nontrivial`. A nontrivial ambient weight may still be identically $-\infty$ on a component of a section.

## Correspondence

Entry numbers are one-based, as in `List.TFAE.out`. In the table, `A` is the removed set, denoted by $E$ in the manuscript. `ExtendsPSH`, `ExtendsHolomorphic` and `IsPSHOn` belong to `KahlerExtension`. The other unqualified names belong to `OTConverse`.

| Statement | Lean representation or proof | Scope |
|---|---|---|
| Definition 1.1 | `HasOTAt` for one weight, `HasOT` for (OT), `HasBoundedOT` for $(\mathrm{OT}_{\mathrm b})$ | All positive codimensions, including points. The estimate uses the diameter of the original domain. `BoundedAboveOn` asks only for an upper bound. |
| Definition 1.2 | `PolarOnLines` | Each component of each line section is contained in the removed set or meets it in a polar set. |
| Theorem 1.3(a) | `converse`, entry 1 | `HasOT cost D`. |
| Theorem 1.3(b) | `converse`, entry 2 | `ExtendsWeightedLines D` for all plurisubharmonic weights. Only holomorphic extension is required. |
| Theorem 1.3(c1) | `converse`, entry 3, `Presentation.domain` and `Presentation.pseudoconvex` | The ambient domain is bounded and pseudoconvex. |
| Theorem 1.3(c2) | `Presentation.subset`, `proper`, `open_sdiff`, `polar` and `eq_sdiff` | The removed set is proper, relatively closed and polar on lines. Removing it gives exactly the specified domain. |
| Theorem 1.3(c3) | `ExtendsPSH D G` | All weights extend to the same ambient domain. |
| Theorem 1.3, final assertions | `converse`, second conjunct | For every pair in (c), `IsEnvelope D G` and $D\subseteq G\subseteq\overline D$. Any second such pair has both entries equal. |
| Theorem 1.4(a′) | `boundedWeights`, entry 1 | `HasBoundedOT cost D`. |
| Theorem 1.4(b′) | `boundedWeights`, entry 2 | `ExtendsLines D (fun _ => 0)`. |
| Theorem 1.4(c′) | `boundedWeights`, entry 3 | `∃ G A, Presentation D G A`. There is no weight extension clause. |
| Theorem 1.4, final assertions | `boundedWeights`, second conjunct | Under (b′) a single bounded envelope works for every pair in (c′). Each removed set has measure zero, and the envelope lies between the domain and each ambient domain. |
| Theorem 1.5, geometry | `separation`, `exists_polar_bump` | The ball has center zero and radius three. The compact set is nonempty, lies in the ball of radius two, and has polar intersection with every line. Its complement in the larger ball is a bounded domain. |
| Theorem 1.5, function | `separation`, `no_extension_of_bump` | A real smooth plurisubharmonic function on this domain has no plurisubharmonic extension to the ball, even allowing the value $-\infty$. |
| Theorem 1.5, envelope and properties | `separation`, `envelope_eq_ball` | The envelope is the full ball. One example has the bounded-weight property and fails the full property for every admissible choice of constants. |
| Lemma 2.1 | `isOTConstant_otConstant` | An explicit family of constants, with its monotonicity and all the required estimates. |
| Theorem 3.4(a) | `envelope_of_lines`, `extensionRegion_subset_closure` | A bounded schlicht envelope contained in the closure of the original domain. |
| Theorem 3.4(b) | `envelope_of_lines`, `Presentation.null` | Relative closedness and measure zero of the difference. |
| Theorem 3.4(c) | `envelope_of_lines`, `Presentation.lines` | Polarity on all reached components. |
| Theorem 4.1(a) | `oneWeight`, entry 1 | Qualitative line extension for the specified weight. All four entries assume the unweighted line property. |
| Theorem 4.1(b) | `oneWeight`, entry 2, `HasPointEstimate` | One finite constant for that weight at all points of finite weight, with prescribed value one. |
| Theorem 4.1(c) | `oneWeight`, entry 3 | Plurisubharmonic extension to the envelope. |
| Theorem 4.1(d) | `oneWeight`, entry 4 | All codimensions with the constants fixed in Lemma 2.1. |

### Bergman kernels of sections

Let $D\subset\mathbb C^m\times\mathbb C^k$ be a bounded domain with $m,k\ge 1$. Write $D_t=\lbrace z:(t,z)\in D\rbrace$ and $\varphi_t(z)=\varphi(t,z)$. Corollary 4.3 asserts that $\log K_{D_t,\varphi_t}(z)$, the logarithm of the weighted diagonal Bergman kernel, is plurisubharmonic in $(t,z)$, with $\log 0=-\infty$. This applies to every plurisubharmonic weight under (OT) and to those bounded above under $(\mathrm{OT}_{\mathrm b})$.

Use `import OTConverse.Weights.Equivalence` for the following steps in comparing a section of $D$ with the corresponding section of its envelope $G$.

1. Obtain the unweighted line test from `HasOT.lines` followed by `ExtendsWeightedLines.zero`, or directly from `HasBoundedOT.lines`. In either case [`envelope_of_lines`](OTConverse/Envelope/Existence.lean) supplies a presentation of $D$ in $G$.
2. For `HasOT`, apply [`ExtendsWeightedLines.extendsPSH`](OTConverse/Weights/Equivalence.lean) to the result of `HasOT.lines` to extend the weight to $G$. For `HasBoundedOT`, use `Presentation.lines` and [`LineDefects.extend_psh`](OTConverse/Weights/Removal.lean) with the given upper bound.
3. [`Presentation.continuation`](OTConverse/Sections/Transfer.lean) extends holomorphic data of finite weighted norm from $D_t$ to $G_t$ with the [same weighted integral](KahlerExtension/Foundations/ExtensionEstimate.lean). For restriction use `KahlerExtension.weightedIntegral_congr_on` and [`KahlerExtension.weightedIntegral_mono_set`](KahlerExtension/Foundations/WeightedIntegral.lean).

Taking suprema to identify the two kernels, applying the variation theorem on $G$ and proving the jump in the kernel for the straight slit in Remark 8.3 are outside the formalization.

## How the proofs fit together

1. [Plane](OTConverse/Plane/) obtains a measure with a lower bound on truncated logarithmic potentials by separation and representation of a positive functional. The [Cauchy transform](OTConverse/Plane/Cauchy.lean) gives a locally square-integrable obstruction. Continuing its divided differences forces the continued transform to agree at every point off the compact set. This argument avoids selecting a nonseparating subset.
2. [Lines](OTConverse/Lines/) and [Envelope](OTConverse/Envelope/) propagate continuation across balls. `extensionRegion` is a union of open sets of simultaneous holomorphic extension inside the closure of the domain. Maximality and the Levi problem give pseudoconvexity. The direct vendored import is in [Holomorphy](OTConverse/Envelope/Holomorphy.lean). `IsEnvelope` packages pseudoconvexity, connectedness, inclusion and simultaneous extension. [Universal](OTConverse/Envelope/Universal.lean) proves `IsEnvelope.isExtension` and `IsEnvelope.existsUnique_map` for Riemann domains, with no assumption of injectivity of the projection.
3. [Sections](OTConverse/Sections/) proves local removal by slicing the weak Cauchy–Riemann equation and using the one-variable result. Transfer first extends the data on the section, using zero on missed components. Both the weighted integral and the diameter in the estimate are preserved.
4. [Weights](OTConverse/Weights/) bounds a single weight by the circle argument. Plurisubharmonic removal uses the upper limit of the original weight, polar barriers on complex lines and a limiting submean inequality. `Presentation.envelope` passes from plurisubharmonic extension to holomorphic extension.
5. [Separation](OTConverse/Separation/) constructs smooth functions with a positive lower bound for the Levi form near their centers. A sum at successive scales compensates the negative part of each Levi form. Outside nested compact neighborhoods the sum stabilizes locally. Uniform line covers with radii $\exp(-jm)$ for $m$ discs give polarity. A function positive at the origin and zero on the sphere of radius two cannot extend to the larger ball by the submean inequality. The shell lemma forces the envelope to contain the ball.

These proofs establish the main statements without translating every intermediate lemma. In particular, the construction for Theorem 1.5 uses its own radii and does not assert the stronger blow-up conclusion of Proposition 7.3. The single test weight of Section 6, the further examples, the geometric question and the literature comparisons are outside this formalization.

## Verification

Lean 4.37.0 and Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` are pinned. Run `python3 -I check.py --fetch` initially and `python3 -I check.py` thereafter. No proof uses `sorry` or a new axiom. The only axiom dependencies of the main theorems are `propext`, `Classical.choice` and `Quot.sound`. The [package checks](FORMALIZATION.md#reproducibility) cover the shared code and the vendored sources as well. The mathematical correspondence in this note requires a separate reading of the statements.
