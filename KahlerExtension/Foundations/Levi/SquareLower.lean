module

public import KahlerExtension.Foundations.Levi.LeviChain

/-!
# Controlling one directional derivative by the Levi form

Smooth nonnegative functions with nonnegative Levi form satisfy
a pointwise bound for Lemmas 3.4(a) and 6.3.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : E → ℝ} {x : E}

/-- If f is nonnegative at `x` and has nonnegative Levi form there in the direction `v`, then the
squared derivative of f in the direction `v` is at most twice the Levi form of f² in that
direction. -/
theorem sq_deriv_le_levi_square (h : ContDiffAt ℝ 2 f x) (hp : 0 ≤ f x)
    (v : E) (hl : 0 ≤ leviValue f x v) :
    (fderiv ℝ f x v) ^ 2 ≤ 2 * leviValue (fun z => f z ^ 2) x v := by
  have hs : deriv (fun t : ℝ => t ^ 2) = fun t => 2 * t := by
    funext t
    simp
  have hs2 : deriv (fun t : ℝ => 2 * t) (f x) = 2 := by
    simp
  have hh := leviValue_comp h (f := fun t : ℝ => t ^ 2)
    ((contDiff_id.pow 2).contDiffAt) v
  simp only [Function.comp_def, hs, hs2] at hh
  nlinarith [mul_nonneg hp hl, sq_nonneg (fderiv ℝ f x (Complex.I • v))]

end KahlerExtension
