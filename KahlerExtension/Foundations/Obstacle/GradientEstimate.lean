module

public import KahlerExtension.Foundations.Obstacle.UpperCurvature

/-!
# A first order remainder estimate

For Lemma 2.2 use the same Taylor estimate for the whole
family of smooth averages with a common gradient bound.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f : E → ℝ}

/-- If the derivative of `f` is Lipschitz with constant `K`, then the first-order Taylor remainder
of `f` at `x` in the direction `v` is at most `K ‖v‖²` in absolute value. -/
theorem remainder_of_lipschitz_gradient {K : NNReal} (hf : Differentiable ℝ f)
    (hL : LipschitzWith K (fderiv ℝ f)) (x v : E) :
    |f (x + v) - f x - fderiv ℝ f x v| ≤ (K : ℝ) * ‖v‖ ^ 2 := by
  have hbound (z : E) (hz : z ∈ closedBall x ‖v‖) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ (K : ℝ) * ‖v‖ := by
    have hh := hL.norm_sub_le z x
    have hz' : ‖z - x‖ ≤ ‖v‖ := by simpa [mem_closedBall, dist_eq_norm] using hz
    exact hh.trans (mul_le_mul_of_nonneg_left hz' K.coe_nonneg)
  have hx : x ∈ closedBall x ‖v‖ := mem_closedBall_self (norm_nonneg v)
  have hxv : x + v ∈ closedBall x ‖v‖ := by simp [mem_closedBall, dist_eq_norm]
  have hh := (convex_closedBall x ‖v‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf z) hbound hx hxv
  simpa [Real.norm_eq_abs, pow_two, mul_assoc] using hh

end KahlerExtension
