/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/SquaredDistance.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Complex.Pseudoconvex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Calculus

/-!
# Squared distance along a differentiable map

For a map `i : V → E` into a real inner product space and a point `a : E`, this file computes the
first and second derivatives of the squared-distance function

`x ↦ ‖i x - a‖ ^ 2`.

A point is critical exactly when the displacement from `a` is orthogonal to the range of `Di`.
The Hessian is twice the sum of the pullback metric term and the pairing of the displacement
with `D²i`. For a holomorphic map between complex normed spaces, the latter terms cancel between
`v` and `I • v`. Consequently the Levi diagonal is exactly `‖Di(v)‖²`, and a holomorphic immersion
pulls squared distance back to a strictly plurisubharmonic function.

These formulas are the local inner-product-space calculation behind squared-distance
exhaustions of closed complex submanifolds. No immersion hypothesis is needed until strict
positivity is deduced.

The same calculus gives the first and second derivatives of the Gaussian
`x ↦ exp (-α ‖x - a‖ ^ 2)` of the squared distance, the classical barrier of Hopf's
boundary-point lemma for elliptic operators with variable coefficients.

The file also computes the Hessian of the radial profile `(σ ‖y - c‖² + ε)^(-β)`, the barrier
of the Krylov–Safonov measure estimate. For the cutoff `(1 - ‖y - c‖² / R²)^(m + 2)` of the local
maximum principle, it gives the range of the base `1 - ‖y - c‖² / R²` on `B(c, R)` and the first
and second derivatives of the base and of the cutoff.

## Main results

* `TauCeti.fderiv_norm_sq_sub_comp`: the first derivative of squared distance along a map.
* `TauCeti.fderiv_norm_sq_sub_comp_eq_zero_iff`: the critical-point normal-vector test.
* `TauCeti.fderiv_fderiv_norm_sq_sub_comp_apply`: the full Hessian formula.
* `TauCeti.contDiff_exp_mul_norm_sq`, `TauCeti.contDiff_exp_mul_norm_sq_sub_sq`: the functions
  `x ↦ exp (α ‖x‖ ^ 2)` and `x ↦ exp (α (‖x‖ ^ 2 - r) ^ 2)` are analytic; the derivative of the
  second is `TauCeti.hasFDerivAt_exp_mul_norm_sq_sub_sq`.
* `TauCeti.contDiff_exp_two_mul_comp_norm_sq`: for an analytic `φ : ℝ → ℝ`, the function
  `x ↦ exp (2 φ (‖x‖ ^ 2))` is analytic; its derivative is
  `TauCeti.hasFDerivAt_exp_two_mul_comp_norm_sq`.
* `TauCeti.hasFDerivAt_exp_neg_mul_norm_sub_sq`,
  `TauCeti.fderiv_fderiv_exp_neg_mul_norm_sub_sq_apply`: the first and second derivatives of
  `x ↦ exp (-α ‖x - a‖ ^ 2)`.
* `TauCeti.fderiv_fderiv_rpow_mul_norm_sq_sub_add_apply`: the Hessian of
  `(σ ‖y - c‖² + ε)^(-β)`.
* `TauCeti.one_sub_norm_sq_sub_div_mem_Ioc`: on `B(c, R)`, `1 - ‖x - c‖² / R²` lies in `(0, 1]`.
* `TauCeti.fderiv_one_sub_norm_sq_sub_div`,
  `TauCeti.fderiv_fderiv_one_sub_norm_sq_sub_div_apply`: the first and second derivatives of
  `1 - ‖y - c‖² / R²`.
* `TauCeti.norm_fderiv_one_sub_norm_sq_sub_div_pow`,
  `TauCeti.fderiv_fderiv_one_sub_norm_sq_sub_div_pow_apply`: the norm of the first derivative and
  the second derivative of `(1 - ‖y - c‖² / R²)^(m + 2)`.
* `TauCeti.fderiv_fderiv_norm_sq_apply_complex`: the real second derivative of complex squared
  norm is twice the real part of the inner product.
* `TauCeti.fderiv_fderiv_norm_sq_sub_comp_add_I_smul`: the complex Hessian identity.
* `TauCeti.re_leviForm_norm_sq_sub_comp_apply_self`: the Levi diagonal of squared distance.
* `TauCeti.isStrictlyPlurisubharmonicAt_norm_sq_sub_comp`: strict plurisubharmonicity along a
  holomorphic immersion.

## References

* J. Milnor, *Morse Theory*, Princeton University Press, 1963, Section 7.
* R. Hain, *Notes on the Morse theory of complex manifolds*, Section 2.
-/

public section

open Complex Function Module
open scoped ContDiff RealInnerProductSpace

namespace TauCeti

section Real

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {i : V → E} {a : E} {x : V}

end Real

section Exp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end Exp

section Rpow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {σ ε : ℝ} {c x : E}

end Rpow

section OneSubNormSqDiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end OneSubNormSqDiv

section Complex

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {i : V → E} {a : E} {x : V}

/-- The real second derivative of the squared norm of a complex inner product space is
`2 * Re ⟪v, w⟫_ℂ`. -/
theorem fderiv_fderiv_norm_sq_apply_complex (x v w : E) :
    fderiv ℝ (fderiv ℝ fun z : E ↦ ‖z‖ ^ 2) x v w = 2 * (inner ℂ v w).re := by
  -- The real inner product of the underlying real inner product space is `Re ⟪v, w⟫_ℂ` by
  -- definition (`real_inner_eq_re_inner`); it is not a global instance, to avoid diamonds.
  let := InnerProductSpace.complexToReal (G := E)
  exact fderiv_fderiv_norm_sq_apply x v w

end Complex

end TauCeti
