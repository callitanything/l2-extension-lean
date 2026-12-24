module

public import KahlerExtension.Ambient.Region
public import KahlerExtension.Foundations.Current.CoeffTrace
public import KahlerExtension.Cutoffs.SmoothRemoval
public import KahlerExtension.Foundations.Plurisubharmonic.Glue

/-!
# The ambient union carries all the extended weights

Lemma 5.2(c). For gluing it suffices that the complement has measure
zero. Here nullity follows from local integrability of the coefficients
and the smooth cutoffs of Lemma 3.1. This proves no capacity bound.
-/

public section

noncomputable section

open Set MeasureTheory Topology Metric
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E] {D : Set E}
  {A : E → E →L[ℂ] E} [FiniteDimensional ℂ E] [BorelSpace E]

/-- Let `D` be open with the smooth cutoffs of Lemma 3.1(a) for a continuous field `A` with
nonnegative quadratic form on `D`. Then square-integrable holomorphic functions on `D` extend
locally across the missing part of `ambientRegion μ D A`, and this part is locally a null set. -/
theorem HasSmoothCutoffs.hasLocalL2Removal_ambientRegion (μ : Measure E) [μ.IsAddHaarMeasure]
    (hs : HasSmoothCutoffs D A) (hD : IsOpen D)
    (hA : ContinuousOn A D) (hp : ∀ x ∈ D, ∀ v, 0 ≤ formValue (A x) v) :
    HasLocalL2Removal μ D (ambientRegion μ D A) := by
  have hcoeff := (isClosedZeroExtension_ambientRegion μ D A).1
  have htrace := hcoeff.trace (stdOrthonormalBasis ℂ E)
  exact hs.local_removal hD hA hp htrace

/-- Let `D` be open with smooth cutoffs for a continuous field `A` with nonnegative quadratic form
on `D`, and let `G` be the ambient region. Then `G \ D` is a null set, and every plurisubharmonic
function φ on `D` has a plurisubharmonic ψ on `G` with ψ = φ on `G ∩ D`. Any two such extensions
agree on all of `G`. The inclusion `D ⊆ G` is not assumed. -/
theorem HasSmoothCutoffs.null_and_extendsPSH_ambientRegion (μ : Measure E) [μ.IsAddHaarMeasure]
    (hs : HasSmoothCutoffs D A) (hD : IsOpen D)
    (hA : ContinuousOn A D) (hp : ∀ x ∈ D, ∀ v, 0 ≤ formValue (A x) v) :
    let G := ambientRegion μ D A
    μ (G \ D) = 0 ∧
    ∀ φ : E → EReal, IsPSHOn φ D →
      ∃ ψ : E → EReal, IsPSHOn ψ G ∧ EqOn ψ φ (G ∩ D) ∧
        ∀ χ : E → EReal, IsPSHOn χ G → EqOn χ φ (G ∩ D) → EqOn χ ψ G := by
  dsimp only
  have hG := isOpen_ambientRegion μ D A
  have hnull := (hs.hasLocalL2Removal_ambientRegion μ hD hA hp).null_complement hG
    ((ambientRegion_subset μ D A).trans interior_subset)
  refine ⟨hnull, ?_⟩
  intro φ hφ
  exact exists_isPSHOn_of_local_of_null (μ := μ) hG hnull (ambientRegion_locally_extends μ A hφ)

/-- Under the hypotheses of `HasSmoothCutoffs.null_and_extendsPSH_ambientRegion` the ambient
region itself satisfies both conditions of Definition 5.1. It is therefore the largest open set
that satisfies them. -/
theorem HasSmoothCutoffs.isAmbientPatch_ambientRegion (μ : Measure E) [μ.IsAddHaarMeasure]
    (hs : HasSmoothCutoffs D A) (hD : IsOpen D)
    (hA : ContinuousOn A D) (hp : ∀ x ∈ D, ∀ v, 0 ≤ formValue (A x) v) :
    IsAmbientPatch μ D A (ambientRegion μ D A) := by
  refine ⟨isOpen_ambientRegion μ D A, ambientRegion_subset μ D A,
    isClosedZeroExtension_ambientRegion μ D A, ?_⟩
  intro φ hφ
  obtain ⟨ψ, hψ, he, _⟩ := (hs.null_and_extendsPSH_ambientRegion μ hD hA hp).2 φ hφ
  exact ⟨ψ, hψ, he⟩

end KahlerExtension
