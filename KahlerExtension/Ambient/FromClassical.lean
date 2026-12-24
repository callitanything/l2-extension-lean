module

public import KahlerExtension.Foundations.Current.ClassicTest
public import KahlerExtension.Foundations.Current.CoeffLocal
public import KahlerExtension.Ambient.RegionHol
public import KahlerExtension.Cutoffs.Smooth.ComponentsMetric

/-!
# Classical closedness on the original domain suffices

Definition 5.1 and Lemmas 5.2(c) and 5.3 for a positive field
with a complete length metric on each connected component. The
vanishing of the exterior derivative is imposed only in the original
open set. No extension of the coefficients is assumed.
-/

public section

noncomputable section

open Set MeasureTheory Topology Metric
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  {μ : Measure E} {D : Set E} {A : E → E →L[ℂ] E} [FiniteDimensional ℂ E] [BorelSpace E]
  [μ.IsAddHaarMeasure]

/-- On an open set `D`, a C¹ field whose exterior derivative vanishes pointwise is closed in the
sense of distributions on `D`. Here the set on which the form is given and the set on which it is
tested are both `D`. -/
theorem IsClassicallyClosed.isClosedZeroExtension (h : IsClassicallyClosed D A)
    (hD : IsOpen D) (hA : ContDiffOn ℝ 1 A D) : IsClosedZeroExtension μ D D A := by
  refine ⟨localCoefficients_of_continuous hD hA.continuousOn, ?_⟩
  intro x hx
  refine ⟨D, hD, hx, ?_⟩
  intro f hf hc ht v w t
  exact h.exteriorTest_eq_zero (μ := μ) hD hA (hf.of_le (by simp)) hc ht v w t

/-- Lemma 5.2(c) from the hypotheses on the form. Let `A` be C¹, positive definite and classically
closed on `D`, with a complete path distance on each connected component. Then `D` lies in the
ambient region and every plurisubharmonic function on `D` extends to it. Openness of `D` follows
from the completeness condition. -/
theorem IsClassicallyClosed.extendsPSH_ambientRegion (h : IsClassicallyClosed D A)
    (hA : ContDiffOn ℝ 1 A D) (hp : ∀ x ∈ D, ∀ v : E, v ≠ 0 → 0 < formValue (A x) v)
    (hd : IsCompleteOnComponents D A) :
    D ⊆ ambientRegion μ D A ∧ ExtendsPSH D (ambientRegion μ D A) := by
  have hD := hd.isOpen
  have hform := h.isClosedZeroExtension (μ := μ) hD hA
  have hs := hd.hasSmoothCutoffs hA.continuousOn hp
  exact ⟨(hform.isAmbientPatch_self hD).subset,
    hform.extendsPSH_ambientRegion hs hD hA.continuousOn (formValue_nonneg_of_pos hp)⟩

/-- Lemma 5.3 from the hypotheses on the form. If `D` is bounded and `A` is C¹, positive definite
and classically closed on `D`, with a complete path distance on each connected component, then
every holomorphic function on `D` extends holomorphically to the ambient region. -/
theorem IsClassicallyClosed.extendsHolomorphic_ambientRegion (h : IsClassicallyClosed D A)
    (hA : ContDiffOn ℝ 1 A D) (hp : ∀ x ∈ D, ∀ v : E, v ≠ 0 → 0 < formValue (A x) v)
    (hd : IsCompleteOnComponents D A) (hb : Bornology.IsBounded D) :
    ExtendsHolomorphic D (ambientRegion μ D A) := by
  have hD := hd.isOpen
  have hform := h.isClosedZeroExtension (μ := μ) hD hA
  have hs := hd.hasSmoothCutoffs hA.continuousOn hp
  exact hform.extendsHolomorphic_ambientRegion hs hD hA.continuousOn (formValue_nonneg_of_pos hp) hb

end KahlerExtension
