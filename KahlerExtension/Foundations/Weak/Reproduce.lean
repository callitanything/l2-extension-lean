module

public import KahlerExtension.Foundations.Weak.Kernel
public import KahlerExtension.Foundations.Weak.Mean
public import KahlerExtension.Foundations.Weak.Rotation
public import Mathlib.Analysis.Convolution

/-!
# Reproduction of holomorphic functions

The normalized rotation-invariant kernel reproduces holomorphic functions
on every ball of its radius. This is the mean-value step in the
regularity argument used for Lemma 3.1(b) of the manuscript.
-/

public section

open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped Convolution

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {r : ℝ}

/-- For every `r > 0` there is a real kernel of class `C¹`, supported in the closed ball of radius
`r` about the origin, whose convolution with `f` at `z` is `f z` for every `z` and every `f`
holomorphic on `closedBall z r`. -/
theorem exists_reproducing_kernel (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) :
    ∃ k : E → ℝ, ContDiff ℝ 1 k ∧ HasCompactSupport k ∧
      tsupport k ⊆ closedBall (0 : E) r ∧
      ∀ (f : E → ℂ) (z : E), DifferentiableOn ℂ f (closedBall z r) →
        (k ⋆[lsmul ℝ ℝ, μ] f) z = f z := by
  obtain ⟨k, hk, hkc, hks, _, hkint, hkrot⟩ := exists_positive_kernel μ hr
  refine ⟨k, hk.of_le (by simp), hkc, hks, ?_⟩
  intro f z hf
  have hmean := circleAverage_integral_rotate (μ := μ) hk.continuous hks hf
  have hconst : Real.circleAverage (fun a : ℂ => ∫ y, k y • f (z - a • y) ∂μ) 0 1 =
      ∫ y, k y • f (z - y) ∂μ := by
    apply Real.circleAverage_const_on_circle
    intro a ha
    have han : ‖a‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using ha
    have hrot := integral_rotate μ (fun y => k y • f (z - y)) han
    simpa only [hkrot a han] using hrot
  rw [hkint, one_smul] at hmean
  rw [convolution_def]
  change (∫ y, k y • f (z - y) ∂μ) = f z
  exact hconst.symm.trans hmean

end KahlerExtension
