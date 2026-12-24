module

public import KahlerExtension.Foundations.Plurisubharmonic.Shift
public import KahlerExtension.Foundations.Weak.Rotation
public import Mathlib.Analysis.Convolution

/-!
# Averaging by a nonnegative radial kernel

For Lemma 6.1, the circle submean property gives a pointwise
lower bound on a smooth average of a bounded truncation.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology ContinuousLinearMap
open scoped Convolution ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u k : E → ℝ} {x : E} {r : ℝ}

/-- Let `k` be a nonnegative continuous kernel of integral one, supported in the closed ball of
radius `r` about the origin and invariant under multiplication by unit complex numbers. If a
bounded measurable function `u` satisfies the submean inequality at `x` on every circle with
radius vector of length at most `r`, then `u x` is at most the convolution of `k` and `u` at
`x`. -/
theorem le_rotational_average (hk : Continuous k) (hc : HasCompactSupport k)
    (hp : ∀ y, 0 ≤ k y) (hs : tsupport k ⊆ closedBall (0 : E) r)
    (hi : (∫ y, k y ∂μ) = 1)
    (hr : ∀ a : ℂ, ‖a‖ = 1 → ∀ y : E, k (a • y) = k y)
    (hm : Measurable u) {C : ℝ} (hb : ∀ z, ‖u z‖ ≤ C)
    (h : ∀ w : E, ‖w‖ ≤ r → u x ≤ circleShift u w x) :
    u x ≤ (k ⋆[lsmul ℝ ℝ, μ] u) x := by
  have hki : Integrable k μ := hk.integrable_of_hasCompactSupport hc
  have hprod : Integrable (fun p : E × Circle => k p.1 * u (x + (p.2 : ℂ) • (-p.1)))
      (μ.prod circleLaw) := by
    have hbase : Integrable (fun p : E × Circle => k p.1) (μ.prod circleLaw) := hki.comp_fst circleLaw
    apply (hbase.norm.const_mul C).mono'
    · have hmap : Measurable (fun p : E × Circle => x + (p.2 : ℂ) • (-p.1)) := by
        fun_prop
      exact (hk.measurable.comp measurable_fst).aestronglyMeasurable.mul
        (hm.comp hmap).aestronglyMeasurable
    · filter_upwards with p
      simp only [Real.norm_eq_abs, abs_mul]
      have hh := hb (x + (p.2 : ℂ) • (-p.1))
      rw [Real.norm_eq_abs] at hh
      nlinarith [abs_nonneg (k p.1)]
  have hshift : Integrable (fun y => k y * circleShift u (-y) x) μ := by
    have hh := hprod.integral_prod_left
    simpa only [circleShift, integral_const_mul] using hh
  have hle : ∀ y : E, u x * k y ≤ k y * circleShift u (-y) x := by
    intro y
    by_cases hy : y ∈ tsupport k
    · have hyr : ‖-y‖ ≤ r := by
        have hh := hs hy
        simpa [mem_closedBall, dist_zero_right] using hh
      have hh := mul_le_mul_of_nonneg_left (h (-y) hyr) (hp y)
      nlinarith
    · have hk0 := image_eq_zero_of_notMem_tsupport hy
      simp [hk0]
  have hbound : u x ≤ ∫ y, k y * circleShift u (-y) x ∂μ := by
    have hh := integral_mono (hki.const_mul (u x)) hshift hle
    simpa [integral_const_mul, hi] using hh
  have hrot (a : Circle) :
      (∫ y, k y * u (x + (a : ℂ) • (-y)) ∂μ) =
        ∫ y, k y * u (x - y) ∂μ := by
    obtain ⟨hpres, hemb⟩ := unit_rotation μ (show ‖(a : ℂ)‖ = 1 by simp)
    have hh := hpres.integral_comp hemb (fun y => k y * u (x - y))
    simpa [hr (a : ℂ) (by simp), smul_neg, sub_eq_add_neg] using hh
  calc
    u x ≤ ∫ y, k y * circleShift u (-y) x ∂μ := hbound
    _ = ∫ y, ∫ a : Circle, k y * u (x + (a : ℂ) • (-y)) ∂circleLaw ∂μ := by
      simp only [circleShift, integral_const_mul]
    _ = ∫ a : Circle, ∫ y, k y * u (x + (a : ℂ) • (-y)) ∂μ ∂circleLaw :=
      integral_integral_swap hprod
    _ = ∫ y, k y * u (x - y) ∂μ := by simp_rw [hrot]; simp
    _ = (k ⋆[lsmul ℝ ℝ, μ] u) x := by simp [convolution_def]

end KahlerExtension
