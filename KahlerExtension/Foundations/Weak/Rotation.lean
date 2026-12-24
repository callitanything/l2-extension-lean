module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Haar integration under unit complex scalars

The smoothing proof of Lemma 3.1(b) and the integral estimate for
Lemma 7.1 of the manuscript use rotation invariance on the section,
independently of the normalization of Haar measure.
-/

public section

open MeasureTheory Set Metric

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Multiplication by a complex number of absolute value one preserves every additive Haar measure
and is a measurable embedding. -/
theorem unit_rotation (μ : Measure E) [μ.IsAddHaarMeasure] {a : ℂ} (ha : ‖a‖ = 1) :
    MeasurePreserving (fun y : E => a • y) μ μ ∧
      MeasurableEmbedding (fun y : E => a • y) := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  let u : ℂˣ := Units.mk0 a ha0
  let e : E ≃ₗᵢ[ℝ] E :=
    { DistribMulAction.toLinearEquiv ℝ E u with
      norm_map' := by
        intro y
        change ‖a • y‖ = ‖y‖
        rw [norm_smul, ha, one_mul] }
  have hm : μ = MeasureTheory.Measure.addHaarScalarFactor μ volume • volume :=
    MeasureTheory.Measure.isAddLeftInvariant_eq_smul μ volume
  have hp : MeasurePreserving e μ μ := by
    refine ⟨e.continuous.measurable, ?_⟩
    rw [hm, Measure.map_smul _ e.continuous.measurable.aemeasurable, e.measurePreserving.map_eq]
  have heq : (e : E → E) = fun y => a • y := by
    funext y
    rfl
  rw [← heq]
  exact ⟨hp, e.toHomeomorph.measurableEmbedding⟩

/-- The integral of a complex-valued function with respect to an additive Haar measure does not
change when its argument is multiplied by a complex number of absolute value one. -/
theorem integral_rotate (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → ℂ)
    {a : ℂ} (ha : ‖a‖ = 1) : (∫ y, f (a • y) ∂μ) = ∫ y, f y ∂μ := by
  obtain ⟨hp, he⟩ := unit_rotation μ ha
  exact hp.integral_comp he f

end KahlerExtension
