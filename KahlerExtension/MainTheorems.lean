module

public import KahlerExtension.Envelope.EnvelopeTheorem
public import KahlerExtension.Envelope.Structure
public import KahlerExtension.Envelope.Uniqueness
public import KahlerExtension.Examples.PuncturedBall
public import KahlerExtension.Examples.UnitBall
public import KahlerExtension.Extension.UnitExtension
public import KahlerExtension.Envelope.Riemann
public import KahlerExtension.Foundations.Potentials.BallPotential
public import KahlerExtension.OhsawaTakegoshi.NormalSolver

/-!
# The main theorems

The final statements of the manuscript, *L² Extension of Holomorphic Functions on Bounded
Complete Kähler Domains*. This module is the entry point of the library.

## Hypotheses

`IsBoundedCompleteKahlerDomain D A` says that `D` is a bounded domain in a finite-dimensional
complex inner product space `E` and that the operator field `A` represents a complete Kähler
form ω on `D`: the form is smooth, positive definite and closed, and its path distance on `D`
is complete. The module `KahlerExtension.Cutoffs.KahlerDomain` explains the encoding. Nothing
else is assumed about `D`. In particular `D` need not be pseudoconvex.

Further notions in the statements:

* `complexVolume E` is Lebesgue measure on `E`, and the unit mass in dimension zero.
* `sectionMap a L` parametrizes the affine subspace `a + L(S)` by the linear isometry `L`.
* `IsPSHOn` allows plurisubharmonic functions with value -∞, also identically on `D`.
* `HasExtensionEstimate μ ν D ι φ C`: every holomorphic function f on the section with finite
  integral of |f|² e^{-φ} has a holomorphic extension F to `D` whose weighted integral is at
  most `C` times that of f.
* `ambientRegion (complexVolume E) D A` is the ambient domain of Definition 5.1, the union of
  the open subsets of the interior of the closure of `D` on which the extension of ω by zero is
  closed and to which every plurisubharmonic function on `D` extends.

## Results

All names are in the namespace `IsBoundedCompleteKahlerDomain`.

* Theorem 1.1, extension with an L² estimate: `hasExtensionEstimate`.
* Theorem 1.2, the ambient domain, in dimension at least two: `exists_ambientDomain`, and
  `ambientRegion_spec` for the domain of Definition 5.1 by name.
* Uniqueness of the ambient domain and independence of the form, from the proof of
  Corollary 1.3:
  `eq_ambientRegion_of_extendsPSH`, `eq_ambientRegion_of_isAmbientPatch` and
  `ambientRegion_congr`.
* Corollary 1.3, in every dimension: `existsUnique_envelope`,
  `eq_ambientRegion_of_extendsHolomorphic` and `isPseudoconvex_iff_ambientRegion_eq`.
* The envelope of holomorphy among Riemann domains, in every dimension:
  `ambientRegion_isExtension` and `existsUnique_map_ambientRegion`.

The unit ball satisfies the hypotheses (`isBoundedCompleteKahlerDomain_unitBall`), and so does the
unit ball without its center in every dimension at least one
(`isBoundedCompleteKahlerDomain_puncturedBall`). In ℂ² the punctured ball is not pseudoconvex
(`not_isPseudoconvex_puncturedBall`). The last two sections apply the theorems to these domains.

The section "Statements for a metric model" gives the same theorems in the namespace
`IsFormDistance`, with `D` the image of an open embedding `e : M → E` of a complete metric space
and with the hypotheses listed one by one.

## External results

All other inputs are proved in this library or in Mathlib, except for the vendored parts of
PaperLib and TauCeti. For the theorems listed under "Results", the docstring names the vendored
results that the proof uses, or refers to the theorem that names them. The theorems for a metric
model, for the unit ball and for the punctured ball are deduced from these and use the same
vendored results, except for `ambientRegion_puncturedBall`, which uses none.
`IsBoundedCompleteKahlerDomain.ambientRegion_basic` and
`IsBoundedCompleteKahlerDomain.ambientRegion_envelope` give the parts of Theorem 1.2 and
Corollary 1.3 that use none.
-/

public section

noncomputable section

open Set MeasureTheory Metric Module Topology
open scoped ContDiff

namespace KahlerExtension

universe u v w

section Main

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E} {A A' : E → E →L[ℂ] E}

/-! ## Theorem 1.1 -/

/-- **Theorem 1.1.** Let `D` be a bounded domain with a complete Kähler form, let H be a complex
affine subspace of codimension `k`, given as the image of `sectionMap a L`, and let φ be
plurisubharmonic on `D`. Every holomorphic function f on `D` ∩ H with finite integral of
|f|² e^{-φ} extends to a holomorphic function F on `D` such that the integral of |F|² e^{-φ}
over `D` is at most C times the integral of |f|² e^{-φ} over `D` ∩ H.

The constant is C = (max(1, diam D)² · 16π)^k, with `regularHyperplaneConstant` = 16π. It
depends only on the diameter and the codimension. There is no hypothesis on the dimension:
`k = 0` and sections of dimension zero are allowed, and H need not meet `D`.

Vendored results: Hörmander's L² theorem on pseudoconvex domains with a smooth solution
(PaperLib), used in `hasDiscSolutions_of_isRegularStrictSublevel`, and formulas for the Levi
form (TauCeti). -/
theorem IsBoundedCompleteKahlerDomain.hasExtensionEstimate
    {S : Type u} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [MeasurableSpace S] [BorelSpace S]
    (h : IsBoundedCompleteKahlerDomain D A) {k : ℕ} (hk : finrank ℂ S + k = finrank ℂ E)
    (a : E) (L : S →ₗᵢ[ℂ] E) {φ : E → EReal} (hφ : IsPSHOn φ D) :
    HasExtensionEstimate (complexVolume E) (complexVolume S) D (sectionMap a L) φ
      (((max 1 (diam D).toNNReal) ^ 2 * regularHyperplaneConstant) ^ k) :=
  h.hasExtensionEstimate_of_regularHyperplane one_le_regularHyperplaneConstant
    hasRegularHyperplaneExtension_one hk a L hφ

/-! ## Theorem 1.2 -/

/-- **Theorem 1.2** for the domain G of Definition 5.1, in dimension at least two. Let `D` be a
bounded domain with a complete Kähler form ω. Then G is a pseudoconvex domain with
`D` ⊆ G ⊆ interior (closure `D`), and:

* (a) G \ `D` is pluripolar.
* (b) The coefficients of ω are locally integrable in G, and the extension of ω by zero is a
  closed positive current on G. Closedness is `IsClosedZeroExtension`, a local condition. For
  an arbitrary test function with compact support in G it gives
  `IsClosedZeroExtension.exteriorTest_eq_zero`. Positivity is tested on nonnegative smooth
  functions with compact support in G and constant vectors. The clause says that the pairing
  is finite and nonnegative. The support condition is needed for the first part: for a test
  function whose support leaves G the integral can diverge. On every ball in G the current is
  dd^c ψ for a plurisubharmonic ψ. This is stated in the sense of distributions
  (`IsWeakLeviPotential`) and also pointwise on the part of the ball in `D`, where ψ is smooth.
* (c) Every plurisubharmonic function on `D` extends to a plurisubharmonic function on G.

Vendored results, used only for the potentials in (b): solution of the ∂̄-equation for smooth
data on convex open sets (PaperLib), and the Newton kernel and Weyl's lemma for harmonic
functions (TauCeti). -/
theorem IsBoundedCompleteKahlerDomain.ambientRegion_spec
    (h : IsBoundedCompleteKahlerDomain D A) (hdim : 2 ≤ finrank ℂ E) :
    let G := ambientRegion (complexVolume E) D A
    IsPseudoconvex G ∧ IsConnected G ∧ D ⊆ G ∧ G ⊆ interior (closure D) ∧
      IsPluripolar (G \ D) ∧ IsClosedZeroExtension (complexVolume E) D G A ∧
      (∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ G → (∀ x, 0 ≤ g x) →
        ∀ v : E, IntegrableOn (fun z => g z * formValue (A z) v) D (complexVolume E) ∧
          0 ≤ ∫ z in D, g z * formValue (A z) v ∂(complexVolume E)) ∧
      (∀ (x : E) (r : ℝ), ball x r ⊆ G → ∃ (ψ : E → EReal) (f : E → ℝ),
        IsPSHOn ψ (ball x r) ∧ IsWeakLeviPotential (complexVolume E) D (ball x r) A ψ ∧
        ContDiffOn ℝ ∞ f (D ∩ ball x r) ∧
        ∀ y ∈ D ∩ ball x r, ψ y = f y ∧ ∀ v, leviValue f y v = formValue (A y) v) ∧
      ExtendsPSH D G := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.ambientRegion_basic
  exact ⟨h1, h2, h3, h4, h5, h6,
    fun g hg hc hs hn v => ⟨h6.integrableOn_mul_formValue h.isOpen hg.continuous hc hs v,
      setIntegral_formValue_nonneg h.isOpen.measurableSet h.formValue_nonneg hn v⟩,
    fun x r hB => IsClosedZeroExtension.exists_potential_on_ball h.isOpen h.contDiffOn
      h.formValue_nonneg h.isClassicallyClosed h6 hdim hB, h7⟩

/-- **Theorem 1.2** as printed, in dimension at least two: for a bounded domain `D` with a
complete Kähler form ω there is a pseudoconvex domain G with `D` ⊆ G ⊆ interior (closure `D`)
such that (a) G \ `D` is pluripolar, (b) the extension of ω by zero is a closed positive current
on G and equals dd^c ψ on every ball in G, for a plurisubharmonic ψ that is smooth on the part
of the ball in `D`, and (c) every plurisubharmonic function on `D` extends to G. The clauses are
those of `ambientRegion_spec`, which describes the same domain by name.

Vendored results: those of `ambientRegion_spec`. -/
theorem IsBoundedCompleteKahlerDomain.exists_ambientDomain
    (h : IsBoundedCompleteKahlerDomain D A) (hdim : 2 ≤ finrank ℂ E) :
    ∃ G : Set E, IsPseudoconvex G ∧ IsConnected G ∧ D ⊆ G ∧ G ⊆ interior (closure D) ∧
      IsPluripolar (G \ D) ∧ IsClosedZeroExtension (complexVolume E) D G A ∧
      (∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ G → (∀ x, 0 ≤ g x) →
        ∀ v : E, IntegrableOn (fun z => g z * formValue (A z) v) D (complexVolume E) ∧
          0 ≤ ∫ z in D, g z * formValue (A z) v ∂(complexVolume E)) ∧
      (∀ (x : E) (r : ℝ), ball x r ⊆ G → ∃ (ψ : E → EReal) (f : E → ℝ),
        IsPSHOn ψ (ball x r) ∧ IsWeakLeviPotential (complexVolume E) D (ball x r) A ψ ∧
        ContDiffOn ℝ ∞ f (D ∩ ball x r) ∧
        ∀ y ∈ D ∩ ball x r, ψ y = f y ∧ ∀ v, leviValue f y v = formValue (A y) v) ∧
      ExtendsPSH D G :=
  ⟨_, h.ambientRegion_spec hdim⟩

/-! ## Corollary 1.3 -/

/-- **Corollary 1.3**, existence and uniqueness. For a bounded domain `D` with a complete Kähler
form there is exactly one pseudoconvex domain Ω that contains `D` and to which every
holomorphic function on `D` extends holomorphically. The printed statement assumes dimension
at least two. Here every dimension is allowed. That this domain is the envelope of holomorphy
of `D` among Riemann domains is `existsUnique_map_ambientRegion`.

Vendored result: the additive Cousin problem on pseudoconvex domains (PaperLib), used in
`IsPseudoconvex.hasDivisionAt` for the uniqueness. -/
theorem IsBoundedCompleteKahlerDomain.existsUnique_envelope
    (h : IsBoundedCompleteKahlerDomain D A) :
    ∃! Ω : Set E, IsPseudoconvex Ω ∧ IsConnected Ω ∧ D ⊆ Ω ∧ ExtendsHolomorphic D Ω :=
  (h.isClassicallyClosed.isClosedZeroExtension (μ := complexVolume E) h.isOpen
    h.contDiffOn_one).unique_region (h.complete.hasSmoothCutoffs h.contDiffOn.continuousOn h.pos)
    h.isOpen h.contDiffOn.continuousOn h.formValue_nonneg h.isConnected h.isBounded
    h.ambientRegion_envelope.1 fun _ hΩ _ _ hy => hΩ.hasDivisionAt hy

/-- **Corollary 1.3**, identification of the domain. A pseudoconvex domain Ω that contains `D`
and to which every holomorphic function on `D` extends is the ambient domain of Definition 5.1,
for every complete Kähler form on `D` and in every dimension.

Vendored result: that of `existsUnique_envelope`. -/
theorem IsBoundedCompleteKahlerDomain.eq_ambientRegion_of_extendsHolomorphic
    (h : IsBoundedCompleteKahlerDomain D A) {Ω : Set E} (hΩ : IsPseudoconvex Ω)
    (hcΩ : IsConnected Ω) (hDΩ : D ⊆ Ω) (hext : ExtendsHolomorphic D Ω) :
    Ω = ambientRegion (complexVolume E) D A :=
  h.existsUnique_envelope.unique ⟨hΩ, hcΩ, hDΩ, hext⟩ h.ambientRegion_envelope

/-- **Corollary 1.3**, last assertion. A bounded domain `D` with a complete Kähler form is
pseudoconvex if and only if it equals its ambient domain, in every dimension.

Vendored result: that of `existsUnique_envelope`. -/
theorem IsBoundedCompleteKahlerDomain.isPseudoconvex_iff_ambientRegion_eq
    (h : IsBoundedCompleteKahlerDomain D A) :
    IsPseudoconvex D ↔ ambientRegion (complexVolume E) D A = D :=
  ⟨fun hD => (h.eq_ambientRegion_of_extendsHolomorphic hD h.isConnected Subset.rfl
    fun f hf => ⟨f, hf, fun _ _ => rfl⟩).symm, fun hD => hD ▸ h.ambientRegion_envelope.1⟩

/-! ## Uniqueness of the ambient domain -/

/-- A pseudoconvex domain G that contains `D` and satisfies the two conditions of
Definition 5.1, closedness of the zero extension and extension of plurisubharmonic functions
from G ∩ `D`, is the ambient domain. Every dimension is allowed.

Vendored result: that of `existsUnique_envelope`. -/
theorem IsBoundedCompleteKahlerDomain.eq_ambientRegion_of_isAmbientPatch
    (h : IsBoundedCompleteKahlerDomain D A) {G : Set E}
    (hG : IsAmbientPatch (complexVolume E) D A G)
    (hpc : IsPseudoconvex G) (hcG : IsConnected G) (hDG : D ⊆ G) :
    G = ambientRegion (complexVolume E) D A := by
  refine h.eq_ambientRegion_of_extendsHolomorphic hpc hcG hDG fun f hf => ?_
  obtain ⟨F, hF, hFf⟩ := h.ambientRegion_envelope.2.2.2 f hf
  exact ⟨F, hF.mono hG.subset, hFf⟩

/-- The domain G of **Theorem 1.2** is unique, by the proof of Corollary 1.3. The assumptions on
G are pseudoconvexity, connectedness, the two inclusions, closedness of the extension of ω by
zero and extension of plurisubharmonic functions. The pluripolarity of G \ `D` and the
potentials on balls are not needed, and every dimension is allowed.

Vendored result: that of `existsUnique_envelope`. -/
theorem IsBoundedCompleteKahlerDomain.eq_ambientRegion_of_extendsPSH
    (h : IsBoundedCompleteKahlerDomain D A) {G : Set E}
    (hG : IsPseudoconvex G) (hcG : IsConnected G) (hDG : D ⊆ G) (hGD : G ⊆ interior (closure D))
    (hzero : IsClosedZeroExtension (complexVolume E) D G A) (hpsh : ExtendsPSH D G) :
    G = ambientRegion (complexVolume E) D A := by
  refine h.eq_ambientRegion_of_isAmbientPatch ⟨hG.isOpen, hGD, hzero, fun φ hφ => ?_⟩ hG hcG hDG
  obtain ⟨ψ, hψ, heq⟩ := hpsh φ hφ
  exact ⟨ψ, hψ, fun x hx => heq hx.2⟩

/-- The proof of **Corollary 1.3** shows that G does not depend on ω. Two complete Kähler forms on
the same bounded domain give the same ambient domain, in every dimension.

Vendored result: that of `existsUnique_envelope`. -/
theorem IsBoundedCompleteKahlerDomain.ambientRegion_congr
    (h : IsBoundedCompleteKahlerDomain D A) (h' : IsBoundedCompleteKahlerDomain D A') :
    ambientRegion (complexVolume E) D A = ambientRegion (complexVolume E) D A' :=
  let ⟨h1, h2, h3, h4⟩ := h.ambientRegion_envelope
  h'.eq_ambientRegion_of_extendsHolomorphic h1 h2 h3 h4

/-! ## The envelope of holomorphy

The paragraph after Remark 6.5. A Riemann domain over `E` is modelled without a manifold
structure, as a topological space `X` with a local homeomorphism `π : X → E`. A function on
`X` is holomorphic if near every point it is a holomorphic function of π (`HolomorphicOver`).
An extension of `D` is such a pair with a continuous map `ι : D → X` such that π ∘ ι is the
inclusion of `D` and every holomorphic function on `D` is F ∘ ι for a holomorphic F on `X`. -/

section Riemann

variable {X : Type w} [TopologicalSpace X] [PreconnectedSpace X] {π : X → E} {ι : D → X}

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Lemma 6.4**. Let `Ω` be pseudoconvex and `D ⊆ Ω` open and nonempty. Let π : X → E be a
local homeomorphism from a connected space with a continuous section ι over `D`, such that every
holomorphic function on `Ω` agrees along ι with a holomorphic function on X. Then the image of
π lies in `Ω`.

Vendored result: that of `existsUnique_envelope`. -/
theorem IsPseudoconvex.range_subset_of_extends [FiniteDimensional ℂ E] {Ω : Set E}
    (hΩ : IsPseudoconvex Ω) (hD : IsOpen D) (hne : D.Nonempty) (hs : D ⊆ Ω)
    (hπ : IsLocalHomeomorph π) (hi : Continuous ι) (hsec : ∀ z : D, π (ι z) = (z : E))
    (hext : ∀ f : E → ℂ, DifferentiableOn ℂ f Ω →
      ∃ F : X → ℂ, HolomorphicOver π F ∧ ∀ z : D, F (ι z) = f z) :
    range π ⊆ Ω :=
  range_subset_of_hasDivisionAt hπ hi hsec hD hne hs hext fun _ hy => hΩ.hasDivisionAt hy

/-- With its inclusion into `E`, the ambient domain G of a bounded domain `D` with a complete
Kähler form is an extension of `D` in the sense of this section: G is connected, the inclusion
is a local homeomorphism, and every holomorphic function on `D` is the restriction of a
holomorphic function on G. No vendored result is used. -/
theorem IsBoundedCompleteKahlerDomain.ambientRegion_isExtension
    (h : IsBoundedCompleteKahlerDomain D A) :
    let G := ambientRegion (complexVolume E) D A
    IsConnected G ∧ IsLocalHomeomorph (Subtype.val : G → E) ∧
      ∃ i : D → G, Continuous i ∧ (∀ z : D, (i z : E) = z) ∧
        ∀ f : E → ℂ, DifferentiableOn ℂ f D →
          ∃ F : G → ℂ, HolomorphicOver (Subtype.val : G → E) F ∧ ∀ z : D, F (i z) = f z := by
  intro G
  obtain ⟨hp, hc, hs, hext⟩ := h.ambientRegion_envelope
  refine ⟨hc, hp.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph,
    fun z => ⟨z, hs z.property⟩, continuous_subtypeVal.subtype_mk _, fun _ => rfl, ?_⟩
  intro f hf
  obtain ⟨F, hF, heq⟩ := hext f hf
  exact ⟨fun y => F y, fun y => ⟨G, F, hp.isOpen, y.property, hF, Filter.EventuallyEq.rfl⟩,
    fun z => heq z.property⟩

/-- The ambient domain G is **the envelope of holomorphy** of a bounded domain `D` with a
complete Kähler form: every extension (X, π, ι) of `D` with X connected has exactly one map P
to G that commutes with the projections to `E`. This map is a local homeomorphism, it
commutes with the maps from `D`, and for every holomorphic f on G the function f ∘ P is the
extension to X of the restriction of f to `D`. Together with `ambientRegion_isExtension` this
is the universal property that defines the envelope. Every dimension is allowed.

Vendored result: that of `existsUnique_envelope`. -/
theorem IsBoundedCompleteKahlerDomain.existsUnique_map_ambientRegion
    (h : IsBoundedCompleteKahlerDomain D A)
    (hπ : IsLocalHomeomorph π) (hi : Continuous ι) (hsec : ∀ z : D, π (ι z) = (z : E))
    (hext : ∀ f : E → ℂ, DifferentiableOn ℂ f D →
      ∃ F : X → ℂ, HolomorphicOver π F ∧ ∀ z : D, F (ι z) = f z) :
    let G := ambientRegion (complexVolume E) D A
    ∃! P : X → G, IsLocalHomeomorph P ∧ (∀ x, (P x : E) = π x) ∧
      (∀ z : D, (P (ι z) : E) = z) ∧
      ∀ f : E → ℂ, DifferentiableOn ℂ f G → ∀ F : X → ℂ, HolomorphicOver π F →
        (∀ z : D, F (ι z) = f z) → ∀ x, F x = f (P x) := by
  intro G
  obtain ⟨hp, _, hs, _⟩ := h.ambientRegion_envelope
  have hr : range π ⊆ G := hp.range_subset_of_extends h.isOpen h.isConnected.nonempty hs hπ hi
    hsec (fun f hf => hext f (hf.mono hs))
  let P : X → G := fun x => ⟨π x, hr (mem_range_self x)⟩
  have hP : IsLocalHomeomorph P :=
    IsLocalHomeomorph.of_comp (g := Subtype.val) (f := P) hπ
      hp.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph (hπ.continuous.subtype_mk _)
  refine ⟨P, ⟨hP, fun _ => rfl, hsec, ?_⟩, fun Q hQ => funext fun x => Subtype.ext (hQ.2.1 x)⟩
  intro f hf F hF heq x
  have hg : HolomorphicOver π (f ∘ π) :=
    fun y => ⟨G, f, hp.isOpen, (P y).property, hf, Filter.EventuallyEq.rfl⟩
  have hcomp : π ∘ ι = (Subtype.val : D → E) := funext hsec
  have hiOpen := hπ.isOpenEmbedding_of_comp (f := ι)
    (hcomp ▸ h.isOpen.isOpenEmbedding_subtypeVal) hi
  have hne : (range ι).Nonempty := by
    obtain ⟨z, hz⟩ := h.isConnected.nonempty
    exact ⟨_, mem_range_self (f := ι) ⟨z, hz⟩⟩
  have hFG : F = f ∘ π := by
    apply hF.eq_of_open hπ hg hiOpen.isOpen_range hne
    rintro _ ⟨z, rfl⟩
    exact (heq z).trans (congrArg f (hsec z).symm)
  exact congrFun hFG x

end Riemann

end Main

/-! ## Statements for a metric model

The same theorems with the hypotheses of `IsBoundedCompleteKahlerDomain.of_isFormDistance` in
place of the bundle. `M` is a complete metric space in any universe, `e` is an open embedding
with image `D`, and the distance of `M` is the path distance of the form. The section variables
`hd`, `he`, `hA`, `hp`, `hclosed`, `hc`, `hb` are hypotheses of every theorem in this section. -/

section MetricModel

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type v} [MetricSpace M] [CompleteSpace M] {e : M → E} {A : E → E →L[ℂ] E}
  (hd : IsFormDistance e A) (he : IsOpenEmbedding e)
  (hA : ContDiffOn ℝ ∞ A (range e))
  (hp : ∀ x ∈ range e, ∀ v : E, v ≠ 0 → 0 < formValue (A x) v)
  (hclosed : IsClassicallyClosed (range e) A)
  (hc : IsConnected (range e)) (hb : Bornology.IsBounded (range e))

include hd he hA hp hclosed hc hb

/-- Theorem 1.1 for a metric model, see `IsBoundedCompleteKahlerDomain.hasExtensionEstimate`. -/
theorem IsFormDistance.hasExtensionEstimate
    {S : Type u} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [MeasurableSpace S] [BorelSpace S] {k : ℕ} (hk : finrank ℂ S + k = finrank ℂ E)
    (a : E) (L : S →ₗᵢ[ℂ] E) (φ : E → EReal) (hφ : IsPSHOn φ (range e)) :
    HasExtensionEstimate (complexVolume E) (complexVolume S) (range e) (sectionMap a L)
      φ (((max 1 (diam (range e)).toNNReal) ^ 2 * regularHyperplaneConstant) ^ k) :=
  (IsBoundedCompleteKahlerDomain.of_isFormDistance hd he hA hp hclosed hc hb).hasExtensionEstimate
    hk a L hφ

/-- Theorem 1.2 for a metric model, see `IsBoundedCompleteKahlerDomain.ambientRegion_spec`. -/
theorem IsFormDistance.ambientRegion_spec (hdim : 2 ≤ finrank ℂ E) :
    let G := ambientRegion (complexVolume E) (range e) A
    IsPseudoconvex G ∧ IsConnected G ∧ range e ⊆ G ∧
      G ⊆ interior (closure (range e)) ∧ IsPluripolar (G \ range e) ∧
      IsClosedZeroExtension (complexVolume E) (range e) G A ∧
      (∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ G → (∀ x, 0 ≤ g x) →
        ∀ v : E, IntegrableOn (fun z => g z * formValue (A z) v) (range e) (complexVolume E) ∧
          0 ≤ ∫ z in range e, g z * formValue (A z) v ∂(complexVolume E)) ∧
      (∀ (x : E) (r : ℝ), ball x r ⊆ G → ∃ (ψ : E → EReal) (f : E → ℝ),
        IsPSHOn ψ (ball x r) ∧
        IsWeakLeviPotential (complexVolume E) (range e) (ball x r) A ψ ∧
        ContDiffOn ℝ ∞ f (range e ∩ ball x r) ∧
        ∀ y ∈ range e ∩ ball x r, ψ y = f y ∧ ∀ v, leviValue f y v = formValue (A y) v) ∧
      ExtendsPSH (range e) G :=
  (IsBoundedCompleteKahlerDomain.of_isFormDistance hd he hA hp hclosed hc hb).ambientRegion_spec
    hdim

/-- Theorem 1.2 as printed for a metric model, see
`IsBoundedCompleteKahlerDomain.exists_ambientDomain`. -/
theorem IsFormDistance.exists_ambientDomain (hdim : 2 ≤ finrank ℂ E) :
    ∃ G : Set E, IsPseudoconvex G ∧ IsConnected G ∧ range e ⊆ G ∧
      G ⊆ interior (closure (range e)) ∧ IsPluripolar (G \ range e) ∧
      IsClosedZeroExtension (complexVolume E) (range e) G A ∧
      (∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ G → (∀ x, 0 ≤ g x) →
        ∀ v : E, IntegrableOn (fun z => g z * formValue (A z) v) (range e) (complexVolume E) ∧
          0 ≤ ∫ z in range e, g z * formValue (A z) v ∂(complexVolume E)) ∧
      (∀ (x : E) (r : ℝ), ball x r ⊆ G → ∃ (ψ : E → EReal) (f : E → ℝ),
        IsPSHOn ψ (ball x r) ∧
        IsWeakLeviPotential (complexVolume E) (range e) (ball x r) A ψ ∧
        ContDiffOn ℝ ∞ f (range e ∩ ball x r) ∧
        ∀ y ∈ range e ∩ ball x r, ψ y = f y ∧ ∀ v, leviValue f y v = formValue (A y) v) ∧
      ExtendsPSH (range e) G :=
  (IsBoundedCompleteKahlerDomain.of_isFormDistance hd he hA hp hclosed hc hb).exists_ambientDomain
    hdim

/-- Existence and uniqueness in Corollary 1.3 for a metric model, see
`IsBoundedCompleteKahlerDomain.existsUnique_envelope`. -/
theorem IsFormDistance.existsUnique_envelope :
    ∃! Ω : Set E, IsPseudoconvex Ω ∧ IsConnected Ω ∧ range e ⊆ Ω ∧
      ExtendsHolomorphic (range e) Ω :=
  (IsBoundedCompleteKahlerDomain.of_isFormDistance hd he hA hp hclosed hc hb).existsUnique_envelope

/-- The domain in Corollary 1.3 for a metric model, see
`IsBoundedCompleteKahlerDomain.eq_ambientRegion_of_extendsHolomorphic`. -/
theorem IsFormDistance.eq_ambientRegion_of_extendsHolomorphic {Ω : Set E}
    (hΩ : IsPseudoconvex Ω) (hcΩ : IsConnected Ω) (hDΩ : range e ⊆ Ω)
    (hext : ExtendsHolomorphic (range e) Ω) :
    Ω = ambientRegion (complexVolume E) (range e) A :=
  (IsBoundedCompleteKahlerDomain.of_isFormDistance hd he hA hp hclosed hc
    hb).eq_ambientRegion_of_extendsHolomorphic hΩ hcΩ hDΩ hext

/-- The last assertion of Corollary 1.3 for a metric model, see
`IsBoundedCompleteKahlerDomain.isPseudoconvex_iff_ambientRegion_eq`. -/
theorem IsFormDistance.isPseudoconvex_iff_ambientRegion_eq :
    IsPseudoconvex (range e) ↔ ambientRegion (complexVolume E) (range e) A = range e :=
  (IsBoundedCompleteKahlerDomain.of_isFormDistance hd he hA hp hclosed hc
    hb).isPseudoconvex_iff_ambientRegion_eq

/-- Uniqueness from the conditions of Definition 5.1 for a metric model, see
`IsBoundedCompleteKahlerDomain.eq_ambientRegion_of_isAmbientPatch`. -/
theorem IsFormDistance.eq_ambientRegion_of_isAmbientPatch {G : Set E}
    (hG : IsAmbientPatch (complexVolume E) (range e) A G)
    (hpc : IsPseudoconvex G) (hcG : IsConnected G) (hDG : range e ⊆ G) :
    G = ambientRegion (complexVolume E) (range e) A :=
  (IsBoundedCompleteKahlerDomain.of_isFormDistance hd he hA hp hclosed hc
    hb).eq_ambientRegion_of_isAmbientPatch hG hpc hcG hDG

/-- Uniqueness of the domain in Theorem 1.2 for a metric model, see
`IsBoundedCompleteKahlerDomain.eq_ambientRegion_of_extendsPSH`. -/
theorem IsFormDistance.eq_ambientRegion_of_extendsPSH {G : Set E}
    (hG : IsPseudoconvex G) (hcG : IsConnected G) (hDG : range e ⊆ G)
    (hGD : G ⊆ interior (closure (range e)))
    (hzero : IsClosedZeroExtension (complexVolume E) (range e) G A)
    (hpsh : ExtendsPSH (range e) G) :
    G = ambientRegion (complexVolume E) (range e) A :=
  (IsBoundedCompleteKahlerDomain.of_isFormDistance hd he hA hp hclosed hc
    hb).eq_ambientRegion_of_extendsPSH hG hcG hDG hGD hzero hpsh

/-- Independence of the form for two metric models with the same image, see
`IsBoundedCompleteKahlerDomain.ambientRegion_congr`. The image of the second model is connected
and bounded because it is that of the first. -/
theorem IsFormDistance.ambientRegion_congr {M' : Type w} [MetricSpace M'] [CompleteSpace M']
    {e' : M' → E} {A' : E → E →L[ℂ] E} (hr : range e = range e')
    (hd' : IsFormDistance e' A') (he' : IsOpenEmbedding e')
    (hA' : ContDiffOn ℝ ∞ A' (range e'))
    (hp' : ∀ x ∈ range e', ∀ v : E, v ≠ 0 → 0 < formValue (A' x) v)
    (hclosed' : IsClassicallyClosed (range e') A') :
    ambientRegion (complexVolume E) (range e) A =
      ambientRegion (complexVolume E) (range e') A' := by
  have h := IsBoundedCompleteKahlerDomain.of_isFormDistance hd he hA hp hclosed hc hb
  rw [hr] at h hc hb ⊢
  exact h.ambientRegion_congr
    (IsBoundedCompleteKahlerDomain.of_isFormDistance hd' he' hA' hp' hclosed' hc hb)

end MetricModel

/-! ## The main theorems on the unit ball

The hypotheses hold together on the unit ball, so the statements are not vacuous.
The ball is pseudoconvex, so this is not an instance of the new case. -/

section UnitBall

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Theorem 1.1 on the unit ball with the form `unitBallForm`. -/
theorem hasExtensionEstimate_unitBall {S : Type u} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] [MeasurableSpace S] [BorelSpace S] {k : ℕ}
    (hk : finrank ℂ S + k = finrank ℂ E) (a : E) (L : S →ₗᵢ[ℂ] E) (φ : E → EReal)
    (hφ : IsPSHOn φ (ball (0 : E) 1)) :
    HasExtensionEstimate (complexVolume E) (complexVolume S) (ball (0 : E) 1) (sectionMap a L) φ
      (((max 1 (diam (ball (0 : E) 1)).toNNReal) ^ 2 * regularHyperplaneConstant) ^ k) :=
  (isBoundedCompleteKahlerDomain_unitBall E).hasExtensionEstimate hk a L hφ

/-- Theorem 1.2 on the unit ball with the form `unitBallForm`. -/
theorem exists_ambientDomain_unitBall (h : 2 ≤ finrank ℂ E) :
    ∃ G : Set E, IsPseudoconvex G ∧ IsConnected G ∧ ball 0 1 ⊆ G ∧
      G ⊆ interior (closure (ball 0 1)) ∧ IsPluripolar (G \ ball 0 1) ∧
      IsClosedZeroExtension (complexVolume E) (ball 0 1) G unitBallForm ∧
      (∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ G → (∀ x, 0 ≤ g x) →
        ∀ v : E,
          IntegrableOn (fun z => g z * formValue (unitBallForm z) v) (ball 0 1) (complexVolume E) ∧
          0 ≤ ∫ z in ball 0 1, g z * formValue (unitBallForm z) v ∂(complexVolume E)) ∧
      (∀ (x : E) (r : ℝ), ball x r ⊆ G → ∃ (ψ : E → EReal) (f : E → ℝ),
        IsPSHOn ψ (ball x r) ∧
        IsWeakLeviPotential (complexVolume E) (ball 0 1) (ball x r) unitBallForm ψ ∧
        ContDiffOn ℝ ∞ f (ball 0 1 ∩ ball x r) ∧
        ∀ y ∈ ball 0 1 ∩ ball x r, ψ y = f y ∧
          ∀ v, leviValue f y v = formValue (unitBallForm y) v) ∧
      ExtendsPSH (ball 0 1) G :=
  (isBoundedCompleteKahlerDomain_unitBall E).exists_ambientDomain h

/-- Corollary 1.3 on the unit ball. -/
theorem existsUnique_envelope_unitBall :
    ∃! Ω : Set E, IsPseudoconvex Ω ∧ IsConnected Ω ∧ ball 0 1 ⊆ Ω ∧
      ExtendsHolomorphic (ball 0 1) Ω :=
  (isBoundedCompleteKahlerDomain_unitBall E).existsUnique_envelope

end UnitBall

/-! ## The main theorems on the punctured unit ball

By `isBoundedCompleteKahlerDomain_puncturedBall` the unit ball without its center satisfies the
hypotheses with the form `puncturedBallForm`, in every dimension at least one. In ℂ² it is not
pseudoconvex (`not_isPseudoconvex_puncturedBall`), so this is an instance of the new case. -/

section PuncturedBall

/-- The hypotheses of the main theorems do not imply that the domain is pseudoconvex. An example in
ℂ² is the unit ball without its center. -/
theorem exists_isBoundedCompleteKahlerDomain_not_isPseudoconvex :
    ∃ (D : Set (EuclideanSpace ℂ (Fin 2)))
      (A : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsBoundedCompleteKahlerDomain D A ∧ ¬ IsPseudoconvex D :=
  ⟨_, _, isBoundedCompleteKahlerDomain_puncturedBall _, not_isPseudoconvex_puncturedBall⟩

/-- Theorem 1.1 on the unit ball without its center with the form `puncturedBallForm`, in every
dimension at least one. -/
theorem hasExtensionEstimate_puncturedBall {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {S : Type u} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] [MeasurableSpace S] [BorelSpace S] {k : ℕ}
    (hk : finrank ℂ S + k = finrank ℂ E) (a : E) (L : S →ₗᵢ[ℂ] E) (φ : E → EReal)
    (hφ : IsPSHOn φ (ball (0 : E) 1 \ {0})) :
    HasExtensionEstimate (complexVolume E) (complexVolume S) (ball (0 : E) 1 \ {0})
      (sectionMap a L) φ
      (((max 1 (diam (ball (0 : E) 1 \ {0})).toNNReal) ^ 2 * regularHyperplaneConstant) ^ k) :=
  (isBoundedCompleteKahlerDomain_puncturedBall E).hasExtensionEstimate hk a L hφ

/-- The ambient domain of the unit ball of ℂ² without its center is the unit ball. Here the ambient
domain is strictly larger than the domain. The proof uses no vendored results. -/
theorem ambientRegion_puncturedBall :
    ambientRegion (complexVolume (EuclideanSpace ℂ (Fin 2))) (ball 0 1 \ {0}) puncturedBallForm =
      ball 0 1 := by
  obtain ⟨hpc, -, hD, hG, -⟩ :=
    (isBoundedCompleteKahlerDomain_puncturedBall (EuclideanSpace ℂ (Fin 2))).ambientRegion_basic
  set G := ambientRegion (complexVolume (EuclideanSpace ℂ (Fin 2))) (ball 0 1 \ {0})
    puncturedBallForm
  have hsub : G ⊆ ball 0 1 := by
    refine hG.trans ((interior_mono (closure_mono sdiff_subset)).trans ?_)
    rw [closure_ball _ one_ne_zero, interior_closedBall _ one_ne_zero]
  refine hsub.antisymm fun z hz => ?_
  by_cases h0 : z = 0
  · subst h0
    by_contra hn
    refine not_isPseudoconvex_puncturedBall ?_
    rwa [← hD.antisymm fun w hw => ⟨hsub hw, fun h => hn (mem_singleton_iff.mp h ▸ hw)⟩] at hpc
  · exact hD ⟨hz, h0⟩

end PuncturedBall

end KahlerExtension
