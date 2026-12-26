# A Converse to the Ohsawa–Takegoshi Extension Theorem for Bounded Domains

[OTConverse.lean](OTConverse.lean) imports all the results. The namespace is `OTConverse`. The main statements are in [MainTheorems](OTConverse/MainTheorems.lean). Numbers in this note refer to the manuscript with the converse, bounded weights and separation as Theorems 1.3, 1.4 and 1.5, respectively.

## Statements

The first two theorems work in any complex inner product space `E : Type` of finite dimension at least two, with its Borel measurable space. `IsBoundedDomain D` means that $D$ is open, connected, nonempty and bounded. The third theorem constructs an example in `EuclideanSpace ℂ (Fin n)` for each $n\ge 2$.

Each of the first two theorems returns an equivalence of three conditions (`List.TFAE`) and a further conclusion about the envelope. The entries below use the one-based indexing of `List.TFAE.out`. For example, the following proof obtains the quantitative estimate from the qualitative line test, without assuming any analytic theorem about extension.

```lean
import OTConverse

open Module OTConverse

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} (hD : IsBoundedDomain D) (hd : 2 ≤ finrank ℂ E)
    (hl : ExtendsWeightedLines D) : HasOT otConstant D :=
  ((converse hD hd isOTConstant_otConstant).1.out 2 1).mp hl
```

### Quantifiers and conventions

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

In the table, `A` is the removed set, denoted by $E$ in the manuscript. `ExtendsPSH`, `ExtendsHolomorphic` and `IsPSHOn` belong to `KahlerExtension`. The other unqualified names belong to `OTConverse`.

| Statement | Lean representation or proof | Scope |
|---|---|---|
| Definition 1.1 | `HasOTAt`, `HasOT`, `HasBoundedOT` | All positive codimensions, including points. The estimate uses the diameter of the original domain. `BoundedAboveOn` asks only for an upper bound. |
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

## How the proofs fit together

1. [Plane](OTConverse/Plane/) obtains a measure with a lower bound on truncated logarithmic potentials by separation and representation of a positive functional. The [Cauchy transform](OTConverse/Plane/Cauchy.lean) gives a locally square-integrable obstruction. Continuing its divided differences forces the continued transform to agree at every point off the compact set. This argument avoids selecting a nonseparating subset.
2. [Lines](OTConverse/Lines/) and [Envelope](OTConverse/Envelope/) propagate continuation across balls. `extensionRegion` is a union of open sets of simultaneous holomorphic extension inside the closure of the domain. Maximality and the Levi problem give pseudoconvexity. The direct vendored import is in [Holomorphy](OTConverse/Envelope/Holomorphy.lean). `IsEnvelope` packages pseudoconvexity, connectedness, inclusion and simultaneous extension. [Universal](OTConverse/Envelope/Universal.lean) proves `IsEnvelope.isExtension` and `IsEnvelope.existsUnique_map` for Riemann domains, with no assumption of injectivity of the projection.
3. [Sections](OTConverse/Sections/) proves local removal by slicing the weak Cauchy–Riemann equation and using the one-variable result. Transfer first extends the data on the section, using zero on missed components. Both the weighted integral and the diameter in the estimate are preserved.
4. [Weights](OTConverse/Weights/) bounds a single weight by the circle argument. Plurisubharmonic removal uses the upper limit of the original weight, polar barriers on complex lines and a limiting submean inequality. `Presentation.envelope` passes from plurisubharmonic extension to holomorphic extension.
5. [Separation](OTConverse/Separation/) constructs smooth functions with a positive lower bound for the Levi form near their centers. A sum at successive scales compensates the negative part of each Levi form. Outside nested compact neighborhoods the sum stabilizes locally. Uniform line covers with radii $\exp(-jm)$ for $m$ discs give polarity. A function positive at the origin and zero on the sphere of radius two cannot extend to the larger ball by the submean inequality. The shell lemma forces the envelope to contain the ball.

These proofs establish the main statements without translating every intermediate lemma. In particular, the construction for Theorem 1.5 uses its own radii and does not assert the stronger blow-up conclusion of Proposition 7.3. The single test weight of Section 6, the further examples, the geometric question and the literature comparisons are outside this formalization.

## Verification

Lean 4.37.0 and Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` are pinned. Run `python3 -I check.py --fetch` initially and `python3 -I check.py` thereafter. No proof uses `sorry` or a new axiom. The only axiom dependencies of the main theorems are `propext`, `Classical.choice` and `Quot.sound`. The [package checks](FORMALIZATION.md#reproducibility) cover the shared code and the vendored sources as well. The mathematical correspondence in this note requires a separate reading of the statements.
