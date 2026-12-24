module

public import KahlerExtension.Foundations.Weak.Kernel
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Averaging against a smooth nonnegative kernel

For Lemma 3.1(a), the smoothing takes place in a real vector space.
The radius is chosen separately for each original cutoff.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
open scoped Convolution

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {r : ℝ} {f k : E → ℝ}

/-- Convolution with a real kernel. -/
def smoothAverage (μ : Measure E) (k f : E → ℝ) (x : E) : ℝ :=
  ∫ y, k y * f (x - y) ∂μ

/-- For every `r` > 0 there is a nonnegative smooth function with compact support and integral one
that vanishes outside the open ball of radius `r` about 0. -/
theorem exists_smooth_kernel (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) :
    ∃ k : E → ℝ, ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧
      (∀ y, 0 ≤ k y) ∧ (∫ y, k y ∂μ) = 1 ∧ Function.support k ⊆ ball (0 : E) r := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let b : ContDiffBump (0 : E) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨b.normed μ, b.contDiff_normed, b.hasCompactSupport_normed, b.nonneg_normed, b.integral_normed, ?_⟩
  rw [b.support_normed_eq]
  exact ball_subset_ball (by dsimp [b]; linarith)

/-- The average of a continuous function against a smooth kernel with compact support is smooth. -/
theorem smoothAverage_contDiff (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hf : Continuous f) : ContDiff ℝ ∞ (smoothAverage μ k f) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  change ContDiff ℝ ∞ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f)
  exact hkc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hk hf.locallyIntegrable

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
/-- If a continuous function has values in [0, 1], then so does its average against a continuous
nonnegative kernel with compact support and integral one. -/
theorem smoothAverage_mem (hk : Continuous k) (hkc : HasCompactSupport k)
    (hkn : ∀ y, 0 ≤ k y) (hki : (∫ y, k y ∂μ) = 1)
    (hf : Continuous f) (hb : ∀ y, f y ∈ Icc (0 : ℝ) 1) (x : E) :
    smoothAverage μ k f x ∈ Icc (0 : ℝ) 1 := by
  have hkint : Integrable k μ := hk.integrable_of_hasCompactSupport hkc
  have hprod : Integrable (fun y => k y * f (x - y)) μ :=
    (hk.mul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hkc.mul_right
  constructor
  · apply integral_nonneg
    intro y
    exact mul_nonneg (hkn y) (hb (x - y)).1
  · calc
      smoothAverage μ k f x ≤ ∫ y, k y ∂μ := by
        apply integral_mono hprod hkint
        intro y
        exact mul_le_of_le_one_right (hkn y) (hb (x - y)).2
      _ = 1 := hki

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- If f equals the constant `c` on the ball of radius `r` about `x`, then its average at `x`
against a kernel of integral one that vanishes outside the ball of radius `r` about 0 is `c`. -/
theorem smoothAverage_eq_const (hs : Function.support k ⊆ ball (0 : E) r)
    (hki : (∫ y, k y ∂μ) = 1) {x : E} {c : ℝ} (hf : ∀ z ∈ ball x r, f z = c) :
    smoothAverage μ k f x = c := by
  have he : (fun y => k y * f (x - y)) = fun y => k y * c := by
    funext y
    by_cases hy : y ∈ Function.support k
    · have hyr : ‖y‖ < r := by simpa [mem_ball_zero_iff] using hs hy
      have hxy : x - y ∈ ball x r := by simpa [mem_ball, dist_eq_norm] using hyr
      rw [hf _ hxy]
    · have hk0 : k y = 0 := Function.notMem_support.mp hy
      simp [hk0]
  unfold smoothAverage
  rw [he, integral_mul_const, hki, one_mul]

end KahlerExtension
