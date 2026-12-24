module

public import KahlerExtension.Foundations.Plurisubharmonic.Shift
public import Mathlib.Analysis.Convolution

/-!
# Preservation of circular means under convolution

The local inequality for one direction passes to the convolution
by averaging over a compactly supported kernel. The function used
in Lemma 6.1 is extended by zero after truncation.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology ContinuousLinearMap
open scoped Convolution ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {u k : E → ℝ} {x : E}

/-- Let `k` be a nonnegative continuous compactly supported kernel and `u` a bounded measurable
function. If the submean inequality for the circle with radius vector `w` holds for `u` at all
points `x - y` with `y` in the support of `k`, then it holds for the convolution of `k` and `u` at
`x`. -/
theorem circleShift_average (hk : Continuous k) (hc : HasCompactSupport k)
    (hp : ∀ y, 0 ≤ k y) (hm : Measurable u) {C : ℝ} (hb : ∀ z, ‖u z‖ ≤ C)
    (w : E) (h : ∀ y ∈ tsupport k, u (x - y) ≤ circleShift u w (x - y)) :
    (k ⋆[lsmul ℝ ℝ, μ] u) x ≤ circleShift (k ⋆[lsmul ℝ ℝ, μ] u) w x := by
  have hki : Integrable k μ := hk.integrable_of_hasCompactSupport hc
  have hmap : Measurable (fun p : E × Circle => (x - p.1) + (p.2 : ℂ) • w) :=
    (measurable_const.sub measurable_fst).add
      ((measurable_subtypeVal.comp measurable_snd).smul measurable_const)
  have hprod : Integrable (fun p : E × Circle => k p.1 * u ((x - p.1) + (p.2 : ℂ) • w))
      (μ.prod circleLaw) := by
    apply ((hki.norm.comp_fst circleLaw).const_mul C).mono'
    · exact (hk.measurable.comp measurable_fst).aestronglyMeasurable.mul
        (hm.comp hmap).aestronglyMeasurable
    · filter_upwards with p
      simp only [Real.norm_eq_abs, abs_mul]
      have hh := hb ((x - p.1) + (p.2 : ℂ) • w)
      rw [Real.norm_eq_abs] at hh
      exact le_trans (mul_le_mul_of_nonneg_left hh (abs_nonneg _)) (by rw [mul_comm])
  have hi : Integrable (fun y => k y * u (x - y)) μ := by
    apply (hki.norm.const_mul C).mono'
    · exact hk.aestronglyMeasurable.mul
        (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    · filter_upwards with y
      simp only [Real.norm_eq_abs, abs_mul]
      have hh := hb (x - y)
      rw [Real.norm_eq_abs] at hh
      exact le_trans (mul_le_mul_of_nonneg_left hh (abs_nonneg _)) (by rw [mul_comm])
  have hj : Integrable (fun y => k y * circleShift u w (x - y)) μ := by
    simpa only [circleShift, integral_const_mul] using hprod.integral_prod_left
  have hle : (∫ y, k y * u (x - y) ∂μ) ≤
      ∫ y, k y * circleShift u w (x - y) ∂μ := by
    apply integral_mono_ae hi hj
    filter_upwards with y
    by_cases hy : y ∈ tsupport k
    · exact mul_le_mul_of_nonneg_left (h y hy) (hp y)
    · have hy0 : k y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hy0]
  have heq : (∫ y, k y * circleShift u w (x - y) ∂μ) =
      circleShift (k ⋆[lsmul ℝ ℝ, μ] u) w x := by
    calc
      (∫ y, k y * circleShift u w (x - y) ∂μ) =
          ∫ y, ∫ a : Circle, k y * u ((x - y) + (a : ℂ) • w) ∂circleLaw ∂μ := by
        simp only [circleShift, integral_const_mul]
      _ = ∫ a : Circle, ∫ y, k y * u ((x - y) + (a : ℂ) • w) ∂μ ∂circleLaw :=
        integral_integral_swap hprod
      _ = circleShift (k ⋆[lsmul ℝ ℝ, μ] u) w x := by
        unfold circleShift
        congr 1
        funext a
        rw [convolution_def]
        congr 1
        funext y
        simp only [lsmul_apply, smul_eq_mul]
        congr 1
        abel_nf
  rw [← heq]
  simpa only [convolution_def, lsmul_apply, smul_eq_mul] using hle

end KahlerExtension
