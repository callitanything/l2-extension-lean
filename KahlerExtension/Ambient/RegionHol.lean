module

public import KahlerExtension.Ambient.Extensions
public import KahlerExtension.Ambient.Division

/-!
# Extension of functions to the ambient union

Weights extend by Lemma 5.2 and holomorphic functions by Lemma 5.3. The
holomorphic extension is unique by density.
-/

public section

noncomputable section

open Set MeasureTheory Topology Metric
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  {μ : Measure E} {D : Set E} {A : E → E →L[ℂ] E} [FiniteDimensional ℂ E] [BorelSpace E]
  [μ.IsAddHaarMeasure]

/-- Lemma 5.2(c). Let the form be closed in the sense of distributions on the open set `D`,
continuous and nonnegative there, with the smooth cutoffs of Lemma 3.1(a). Then every
plurisubharmonic function on `D` extends to the ambient region. -/
theorem IsClosedZeroExtension.extendsPSH_ambientRegion (hform : IsClosedZeroExtension μ D D A)
    (hs : HasSmoothCutoffs D A) (hD : IsOpen D)
    (hA : ContinuousOn A D) (hp : ∀ x ∈ D, ∀ v, 0 ≤ formValue (A x) v) :
    ExtendsPSH D (ambientRegion μ D A) := by
  intro φ hφ
  obtain ⟨ψ, hψ, heq, hunique⟩ := (hs.null_and_extendsPSH_ambientRegion μ hD hA hp).2 φ hφ
  refine ⟨ψ, hψ, ?_⟩
  intro x hx
  exact heq ⟨(hform.isAmbientPatch_self hD).subset hx, hx⟩

/-- Lemma 5.3. If in addition to the hypotheses of
`IsClosedZeroExtension.extendsPSH_ambientRegion` the set `D` is bounded, then every holomorphic
function on `D` extends holomorphically to the ambient region. -/
theorem IsClosedZeroExtension.extendsHolomorphic_ambientRegion
    (hform : IsClosedZeroExtension μ D D A)
    (hs : HasSmoothCutoffs D A) (hD : IsOpen D)
    (hA : ContinuousOn A D) (hp : ∀ x ∈ D, ∀ v, 0 ≤ formValue (A x) v)
    (hb : Bornology.IsBounded D) : ExtendsHolomorphic D (ambientRegion μ D A) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hDG : D ⊆ ambientRegion μ D A := (hform.isAmbientPatch_self hD).subset
  exact (hs.hasLocalL2Removal_ambientRegion μ hD hA hp).extends_holomorphic hD
    (isOpen_ambientRegion μ D A)
    hDG hb.measure_lt_top (hform.extendsPSH_ambientRegion hs hD hA hp)

/-- Lemma 5.3 with uniqueness. Under the hypotheses of
`IsClosedZeroExtension.extendsHolomorphic_ambientRegion`, each holomorphic `f` on `D` has a
holomorphic extension to the ambient region, and any two extensions agree at every point of the
region. -/
theorem IsClosedZeroExtension.exists_unique_holomorphic_ambientRegion
    (hform : IsClosedZeroExtension μ D D A)
    (hs : HasSmoothCutoffs D A) (hD : IsOpen D)
    (hA : ContinuousOn A D) (hp : ∀ x ∈ D, ∀ v, 0 ≤ formValue (A x) v)
    (hb : Bornology.IsBounded D) (f : E → ℂ) (hf : DifferentiableOn ℂ f D) :
    let G := ambientRegion μ D A
    ∃ F : E → ℂ, DifferentiableOn ℂ F G ∧ EqOn F f D ∧
      ∀ H : E → ℂ, DifferentiableOn ℂ H G → EqOn H f D → EqOn H F G := by
  apply unique_extension_of_dense (hform.extendsHolomorphic_ambientRegion hs hD hA hp hb)
    (hform.isAmbientPatch_self hD).subset ((ambientRegion_subset μ D A).trans interior_subset) f hf

end KahlerExtension
