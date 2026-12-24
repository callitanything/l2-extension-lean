module

public import KahlerExtension.Foundations.Plurisubharmonic.Circle
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Integration of translated circular averages

Fubini and translation invariance for the proof of the trace estimate
in Lemma 7.1. The deficit will be localized to an integrable function
on the whole section.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Average of the translates by all complex phases of one vector. -/
def circleShift (u : E → ℝ) (w z : E) : ℝ :=
  ∫ a : Circle, u (z + (a : ℂ) • w) ∂circleLaw

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ}

/-- For an integrable measurable function `u`, the function `(z, a) ↦ u (z + a w)` is integrable
for the product of the given measure and `circleLaw`. -/
theorem integrable_circle_translate (hu : Integrable u μ) (hm : Measurable u) (w : E) :
    Integrable (fun p : E × Circle => u (p.1 + (p.2 : ℂ) • w)) (μ.prod circleLaw) := by
  have hmap : Measurable (fun p : E × Circle => p.1 + (p.2 : ℂ) • w) := by
    exact measurable_fst.add ((measurable_subtypeVal.comp measurable_snd).smul measurable_const)
  have hstrong : AEStronglyMeasurable (fun p : E × Circle => u (p.1 + (p.2 : ℂ) • w)) (μ.prod circleLaw) :=
    (hm.comp hmap).aestronglyMeasurable
  apply (integrable_prod_iff' hstrong).2
  constructor
  · filter_upwards with a
    exact (measurePreserving_add_right μ ((a : ℂ) • w)).integrable_comp_of_integrable hu
  · have heq : (fun a : Circle => ∫ x, ‖u (x + (a : ℂ) • w)‖ ∂μ) =
        (fun _ : Circle => ∫ x, ‖u x‖ ∂μ) := by
      funext a
      exact integral_add_right_eq_self (fun x => ‖u x‖) _
    rw [heq]
    exact integrable_const _

/-- The circular average `circleShift u w` of an integrable measurable function is integrable. -/
theorem integrable_circleShift (hu : Integrable u μ) (hm : Measurable u) (w : E) :
    Integrable (circleShift u w) μ := by
  exact (integrable_circle_translate hu hm w).integral_prod_left

/-- Circular averaging is symmetric: for `u` integrable and measurable and `η` bounded and
continuous, the average can be moved from `u` to `η` in the integral of their product. -/
theorem integral_mul_circleShift (hu : Integrable u μ) (hm : Measurable u) (w : E)
    {η : E → ℝ} (hη : Continuous η) {C : ℝ} (hb : ∀ z, ‖η z‖ ≤ C) :
    (∫ z, η z * circleShift u w z ∂μ) = ∫ z, u z * circleShift η w z ∂μ := by
  have hi := integrable_circle_translate hu hm w
  have hmul : Integrable (fun p : E × Circle => η p.1 * u (p.1 + (p.2 : ℂ) • w))
      (μ.prod circleLaw) := by
    apply (hi.norm.const_mul C).mono'
    · exact (hη.measurable.comp measurable_fst).aestronglyMeasurable.mul hi.aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb p.1) (abs_nonneg _)
  have htrans (a : Circle) :
      (∫ z, η z * u (z + (a : ℂ) • w) ∂μ) =
        ∫ z, u z * η (z - (a : ℂ) • w) ∂μ := by
    have h := integral_add_right_eq_self (μ := μ)
      (fun z => u z * η (z - (a : ℂ) • w)) ((a : ℂ) • w)
    simpa [mul_comm] using h
  calc
    (∫ z, η z * circleShift u w z ∂μ) =
        ∫ z, ∫ a : Circle, η z * u (z + (a : ℂ) • w) ∂circleLaw ∂μ := by
      simp only [circleShift, integral_const_mul]
    _ = ∫ a : Circle, ∫ z, η z * u (z + (a : ℂ) • w) ∂μ ∂circleLaw :=
      integral_integral_swap hmul
    _ = ∫ a : Circle, ∫ z, u z * η (z - (a : ℂ) • w) ∂μ ∂circleLaw := by
      simp_rw [htrans]
    _ = ∫ a : Circle, ∫ z, u z * η (z + (a : ℂ) • w) ∂μ ∂circleLaw := by
      simpa [sub_eq_add_neg] using circleLaw_integral_neg (fun a => ∫ z, u z * η (z + (a : ℂ) • w) ∂μ)
    _ = ∫ z, ∫ a : Circle, u z * η (z + (a : ℂ) • w) ∂circleLaw ∂μ := by
      have hmap : Measurable (fun p : E × Circle => p.1 + (p.2 : ℂ) • w) :=
        measurable_fst.add ((measurable_subtypeVal.comp measurable_snd).smul measurable_const)
      have hu' : Integrable (fun p : E × Circle => u p.1) (μ.prod circleLaw) := hu.comp_fst circleLaw
      have hpos : Integrable (fun p : E × Circle => u p.1 * η (p.1 + (p.2 : ℂ) • w)) (μ.prod circleLaw) := by
        apply (hu'.norm.const_mul C).mono'
        · exact (hm.comp measurable_fst).aestronglyMeasurable.mul (hη.measurable.comp hmap).aestronglyMeasurable
        · filter_upwards with p
          simp only [Real.norm_eq_abs, abs_mul]
          have hh := hb (p.1 + (p.2 : ℂ) • w)
          rw [Real.norm_eq_abs] at hh
          nlinarith [abs_nonneg (u p.1)]
      exact (integral_integral_swap hpos).symm
    _ = ∫ z, u z * circleShift η w z ∂μ := by
      simp only [circleShift, integral_const_mul]

end KahlerExtension
