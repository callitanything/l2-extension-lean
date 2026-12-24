module

public import KahlerExtension.Foundations.Plurisubharmonic.Tent
public import KahlerExtension.Foundations.Plurisubharmonic.Shift
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# An integral bound for the loss under circular averaging

In Lemma 7.1 move the average to the test function. Antipodal
symmetry cancels the linear term and the remaining loss is at most
the squared norm of the shift times the total integral.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The average of `ballTest x R` over the circle with center `z` and radius vector `w` lies
between `ballTest x R z - ‖w‖²` and `R²`. -/
theorem circleShift_ballTest_bound (x : E) (R : ℝ) (w z : E) :
    circleShift (ballTest x R) w z ∈ Icc (ballTest x R z - ‖w‖ ^ 2) (R ^ 2) := by
  let f : Circle → ℝ := fun a => ballTest x R (z + (a : ℂ) • w)
  have hf : Continuous f := by
    dsimp [f]
    exact (ballTest_continuous x R).comp (continuous_const.add (continuous_subtypeVal.smul continuous_const))
  have hi : Integrable f circleLaw := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hn : (∫ a, f (-a) ∂circleLaw) = ∫ a, f a ∂circleLaw := circleLaw_integral_neg f
  have hs : ∀ a : Circle, 2 * ballTest x R z - 2 * ‖w‖ ^ 2 ≤ f a + f (-a) := by
    intro a
    have hp := ballTest_second x R z ((a : ℂ) • w)
    simpa [f, norm_smul, Circle.norm_coe, sub_eq_add_neg] using hp
  have hneg : Integrable (fun a => f (-a)) circleLaw :=
    (hf.comp continuous_neg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl := integral_mono (integrable_const _) (hi.add hneg) hs
  change (∫ _ : Circle, (2 * ballTest x R z - 2 * ‖w‖ ^ 2) ∂circleLaw) ≤
    ∫ a : Circle, f a + f (-a) ∂circleLaw at hl
  rw [integral_add hi hneg, hn] at hl
  have hu := integral_mono hi (integrable_const (R ^ 2)) (fun a => (ballTest_mem x R _).2)
  change ballTest x R z - ‖w‖ ^ 2 ≤ ∫ a, f a ∂circleLaw ∧ ∫ a, f a ∂circleLaw ≤ R ^ 2
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hl hu
  constructor <;> linarith

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ}

/-- For `u` integrable and measurable, the product of `ballTest x R` with the difference
`u - circleShift u w` is integrable. -/
theorem integrable_test_diff (hu : Integrable u μ) (hm : Measurable u)
    (x : E) (R : ℝ) (w : E) :
    Integrable (fun z => ballTest x R z * (u z - circleShift u w z)) μ := by
  have hi := hu.sub (integrable_circleShift hu hm w)
  apply hi.bdd_mul (ballTest_continuous x R).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (ballTest_mem x R z).1]
  exact (ballTest_mem x R z).2

/-- For `u ≥ 0` integrable and measurable, the integral of `ballTest x R` times the difference
`u - circleShift u w` is at most `‖w‖²` times the integral of `u`. -/
theorem integral_test_diff_le (hu : Integrable u μ) (hm : Measurable u)
    (h0 : ∀ z, 0 ≤ u z) (x : E) (R : ℝ) (w : E) :
    (∫ z, ballTest x R z * (u z - circleShift u w z) ∂μ) ≤
      ‖w‖ ^ 2 * (∫ z, u z ∂μ) := by
  have hb (z : E) : ‖ballTest x R z‖ ≤ R ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (ballTest_mem x R z).1]
    exact (ballTest_mem x R z).2
  have hi := hu.bdd_mul (ballTest_continuous x R).aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have hj := (integrable_circleShift hu hm w).bdd_mul (ballTest_continuous x R).aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have heq := integral_mul_circleShift hu hm w (ballTest_continuous x R) hb
  have hsm : AEStronglyMeasurable (circleShift (ballTest x R) w) μ := by
    have hc : Continuous (fun p : E × Circle => ballTest x R (p.1 + (p.2 : ℂ) • w)) := by
      exact (ballTest_continuous x R).comp (continuous_fst.add ((continuous_subtypeVal.comp continuous_snd).smul continuous_const))
    exact hc.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hbound (z : E) : ‖circleShift (ballTest x R) w z‖ ≤ R ^ 2 := by
    have hnon : 0 ≤ circleShift (ballTest x R) w z := by
      apply integral_nonneg
      intro a
      exact (ballTest_mem x R _).1
    rw [Real.norm_eq_abs, abs_of_nonneg hnon]
    exact (circleShift_ballTest_bound x R w z).2
  have hk : Integrable (fun z => u z * circleShift (ballTest x R) w z) μ :=
    hu.mul_bdd hsm (Filter.Eventually.of_forall hbound)
  have hineq : (∫ z, ballTest x R z * u z - u z * circleShift (ballTest x R) w z ∂μ) ≤
      ∫ z, ‖w‖ ^ 2 * u z ∂μ := by
    apply integral_mono (hi.sub hk) (hu.const_mul _)
    intro z
    have hz := (circleShift_ballTest_bound x R w z).1
    change ballTest x R z * u z - u z * circleShift (ballTest x R) w z ≤ ‖w‖ ^ 2 * u z
    nlinarith [mul_nonneg (h0 z) (sub_nonneg.mpr hz)]
  rw [integral_sub hi hk, integral_const_mul] at hineq
  rw [show (fun z => ballTest x R z * (u z - circleShift u w z)) =
      (fun z => ballTest x R z * u z - ballTest x R z * circleShift u w z) from by funext z; ring,
    integral_sub hi hj, heq]
  exact hineq

end KahlerExtension
