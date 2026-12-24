module

public import KahlerExtension.Foundations.Obstacle.DilatedAverage

/-!
# A uniform upper bound for the smoothing error

Pair opposite points in the kernel of Lemma 2.2 to cancel
the linear change in the envelope.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] {C : ℝ}
  {k : E → ℝ}

/-- If the centered second differences of a continuous function `u` are bounded above with
constant `C ≥ 0`, then averaging at scale `d` with a kernel supported in the unit ball increases
`u` by at most `C d²` at every point. -/
theorem dilatedAverage_upper (hu : Continuous u) (h : HasUpperDifference C u)
    (hC : 0 ≤ C) (hk : IsAverageKernel μ 1 k) (d : ℝ) (x : E) :
    dilatedAverage μ k d u x ≤ u x + C * d ^ 2 := by
  let f : E → ℝ := fun y => u (x - d • y) * k y
  let g : E → ℝ := fun y => u (x + d • y) * k y
  let b : E → ℝ := fun y => (2 * u x + 2 * C * d ^ 2) * k y
  have hf : Integrable f μ :=
    ((hu.comp (continuous_const.sub (continuous_const.smul continuous_id))).mul hk.2.1.continuous).integrable_of_hasCompactSupport hk.2.2.1.mul_left
  have hg : Integrable g μ :=
    ((hu.comp (continuous_const.add (continuous_const.smul continuous_id))).mul hk.2.1.continuous).integrable_of_hasCompactSupport hk.2.2.1.mul_left
  have hb : Integrable b μ := (hk.2.1.continuous.integrable_of_hasCompactSupport hk.2.2.1).const_mul _
  have hneg (y : E) : k (-y) = k y := by
    have hh := hk.2.2.2.2.2.2 (-1 : ℂ) (by simp) y
    simpa using hh
  have heq : (∫ y, g y ∂μ) = ∫ y, f y ∂μ := by
    have hh := integral_neg_eq_self (μ := μ) f
    calc
      _ = ∫ y, f (-y) ∂μ := by
        apply integral_congr_ae
        filter_upwards with y
        simp [f, g, hneg]
      _ = _ := hh
  have hp (y : E) : f y + g y ≤ b y := by
    by_cases hy : y ∈ tsupport k
    · have hyn : ‖y‖ ≤ 1 := by
        have hh := hk.2.2.2.1 hy
        simpa [mem_closedBall, dist_zero_right] using hh
      have hn : ‖d • y‖ ^ 2 ≤ d ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hh : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
        nlinarith [sq_nonneg d]
      have hh := h x (d • y)
      have hdiff : u (x - d • y) + u (x + d • y) ≤ 2 * u x + 2 * C * d ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hdiff (hk.2.2.2.2.1 y)
      dsimp [f, g, b]
      nlinarith
    · have hkz := image_eq_zero_of_notMem_tsupport hy
      simp [f, g, b, hkz]
  have hh := integral_mono (hf.add hg) hb hp
  change (∫ y, f y + g y ∂μ) ≤ ∫ y, b y ∂μ at hh
  rw [integral_add hf hg, heq] at hh
  have hbval : (∫ y, b y ∂μ) = 2 * u x + 2 * C * d ^ 2 := by
    simp [b, integral_const_mul, hk.2.2.2.2.2.1]
  rw [hbval] at hh
  change (∫ y, f y ∂μ) ≤ u x + C * d ^ 2
  linarith

end KahlerExtension
