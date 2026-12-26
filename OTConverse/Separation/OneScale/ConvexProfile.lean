module

public import KahlerExtension.Foundations.Levi.LeviChain
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # A smooth convex positive part -/

public section

noncomputable section

open Polynomial
open scoped ContDiff
open KahlerExtension

namespace OTConverse

/-- A smooth convex function vanishing on the negative half-line. -/
@[expose] def convexPositive (t : ℝ) : ℝ := t * expNegInvGlue t

/-- The positive-part profile is infinitely differentiable. -/
theorem convexPositive_smooth : ContDiff ℝ ∞ convexPositive :=
  contDiff_id.mul expNegInvGlue.contDiff

/-- The derivative of the positive-part profile. -/
theorem convexPositive_deriv (t : ℝ) :
    deriv convexPositive t = (1 + t⁻¹) * expNegInvGlue t := by
  have hd := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t
  simp only [eval_one, one_mul, derivative_one, sub_zero] at hd
  have hp := (hasDerivAt_id t).mul hd
  have he : t * (t⁻¹ ^ 2 * expNegInvGlue t) = t⁻¹ * expNegInvGlue t := by
    by_cases ht : t = 0
    · simp [ht]
    · field_simp
  have hfun : (id * fun x : ℝ => expNegInvGlue x) = convexPositive := by
    funext x
    rfl
  rw [hfun] at hp
  have hd' : deriv convexPositive t = expNegInvGlue t +
      t * (t⁻¹ ^ 2 * expNegInvGlue t) := by
    simpa [convexPositive, Polynomial.eval_mul, Polynomial.eval_pow] using hp.deriv
  rw [hd', he]
  ring

/-- The second derivative of the positive-part profile. -/
theorem convexPositive_second_deriv (t : ℝ) :
    deriv (deriv convexPositive) t = t⁻¹ ^ 3 * expNegInvGlue t := by
  have hd := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 + X) t
  simp only [eval_add, eval_one, eval_X, derivative_add, derivative_one, derivative_X,
    zero_add] at hd
  have he : X ^ 2 * ((1 : ℝ[X]) + X - 1) = X ^ 3 := by ring
  rw [he] at hd
  simp only [eval_pow, eval_X] at hd
  have heq : deriv convexPositive = fun x : ℝ => (1 + x⁻¹) * expNegInvGlue x := by
    funext x
    exact convexPositive_deriv x
  rw [heq]
  exact hd.deriv

/-- Both derivatives of the positive-part profile are nonnegative. -/
theorem convexPositive_derivs_nonneg (t : ℝ) :
    0 ≤ deriv convexPositive t ∧ 0 ≤ deriv (deriv convexPositive) t := by
  rw [convexPositive_deriv, convexPositive_second_deriv]
  by_cases ht : 0 < t
  · exact ⟨mul_nonneg (by positivity) (expNegInvGlue.nonneg _),
      mul_nonneg (by positivity) (expNegInvGlue.nonneg _)⟩
  · have hzero := expNegInvGlue.zero_of_nonpos (le_of_not_gt ht)
    simp [hzero]

end OTConverse
