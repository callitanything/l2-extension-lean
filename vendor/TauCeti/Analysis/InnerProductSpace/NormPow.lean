/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/NormPow.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Real powers of the norm

Mathlib computes the derivative of `x ↦ ‖x‖ ^ p` on the whole inner-product space when
`1 < p`.  Negative powers, which occur in the Newtonian kernel, are smooth only away from the
origin.  This file supplies the corresponding local derivative, Hessian, and Laplacian formulas
under the explicit hypothesis `x ≠ 0`, together with the Laplacian of the dipole-type product
`x ↦ ⟪a, x⟫ ‖x‖^p`.  The critical exponents give the functions `‖x‖^(2 - dim E)` and
`⟪a, x⟫ ‖x‖^(-dim E)`, harmonic away from the origin, from which the Poisson kernel of a ball is
assembled. The logarithm of the norm, the limit of `(‖x‖ ^ p - 1) / p` as `p → 0`, has
derivative `‖x‖⁻² ⟨x, ·⟩` and Laplacian `(dim E - 2) / ‖x‖²` away from the origin. From these
follow the gradient and the Laplacian of a radial function `w(log ‖x‖) - log ‖x‖`, the conformal
exponent of a rotationally symmetric metric written over flat space.

The Hessian is bounded by `‖x‖ ^ (p - 2)` in size and, for `p ≤ 3`, by `‖a - b‖ ‖b‖ ^ (p - 3)`
in its variation between points `a` and `b` with `2 ‖a - b‖ ≤ ‖b‖`.  For negative `p` these are
the size and smoothness estimates of a singular integral kernel.  For `2 < p ≤ 3` they make the
Hessian `(p - 2)`-Hölder on the whole space, and no better near the origin, where it vanishes: the
radial power `‖x‖ ^ (2 + α)` is a `C^{2,α}` function that is not `C^{2,β}` for `β > α`.

The first derivative proof adapts Mathlib's `hasFDerivAt_norm_rpow`, retaining its norm-square
chain-rule argument while replacing the global exponent hypothesis with the local condition
`x ≠ 0`.

For positive exponents, `contDiff_norm_rpow_of_lt` additionally gives global `Cᵏ` regularity
whenever `k < p`, including the behavior at the origin, on arbitrary real inner-product spaces.

## Main declarations

* `contDiffAt_norm_rpow_of_ne`: an arbitrary real power is smooth away from zero.
* `hasFDerivAt_norm_rpow_of_ne`: the derivative of an arbitrary real power away from zero.
* `norm_fderiv_norm_rpow_of_ne`: that derivative has norm `|p| ‖x‖ ^ (p - 1)`.
* `isBigO_fderiv_norm_rpow_cobounded`: that derivative is `O(‖x‖ ^ (p - 1))` at infinity.
* `gradient_norm_rpow_of_ne`: the corresponding gradient `p ‖x‖ ^ (p - 2) x`.
* `hasFDerivAt_norm_rpow_smul_self`: for `r ≥ 0` the map `y ↦ ‖y‖ ^ r • y` is differentiable
  everywhere, including at the origin.
* `norm_fderiv_norm_rpow_smul_self_le`, `norm_norm_rpow_smul_self_sub_le`,
  `contDiff_norm_rpow_smul_self`: for `r ≥ 0` the radial field has derivative bounded by
  `(1 + r) ‖x‖ ^ r`, a difference bound using the maximum of the two norms, and global `C¹`
  regularity.
* `hasFDerivAt_norm_of_ne`: the derivative of the norm itself away from zero.
* `hasFDerivAt_norm_rpow_smul_self_of_ne`, `fderiv_norm_rpow_smul_self_of_ne`,
  `norm_rpow_smul_id_add_smulRight_le`, `trace_rpow_smul_id_add_smulRight`: the derivative of the
  radial field `x ↦ ‖x‖ ^ p • x` away from zero, its size `O(‖x‖ ^ p)`, and its trace
  `(dim E + p) ‖x‖ ^ p`.
* `continuous_norm_rpow_smul_self`: for `p > -1` the radial field is continuous at the origin.
* `norm_norm_rpow_smul_sub_le`: for `p ≤ 0` the radial field changes by `O(‖a - b‖ ‖b‖ ^ p)`
  between points `a` and `b` with `2 ‖a - b‖ ≤ ‖b‖`.
* `norm_fderiv_norm_rpow_neg_smul_self_sub_le`: for `s ≥ 0` the derivative of
  `x ↦ ‖x‖ ^ (-s) • x` changes by `O(‖a - b‖ ‖b‖ ^ (-s - 1))` between such points, via the
  estimates `norm_sq_smul_sub_smul_inner_smul_sub_le` and `norm_rpow_smul_sub_mul_add_le`.
* `DifferentiableAt.hasFDerivAt_comp_norm`, `ContDiff.comp_norm`: the derivative and the
  smoothness of a radial function `x ↦ ψ ‖x‖` when `ψ` vanishes near `0`.
* `differentiableAt_comp_norm_iff`: away from the origin, a radial function `x ↦ ψ ‖x‖` is
  differentiable exactly where `ψ` is differentiable at `‖x‖`.
* `iteratedFDeriv_two_norm_rpow_apply`: the Hessian of an arbitrary real power away from zero.
* `norm_iteratedFDeriv_two_norm_rpow_le`: the Hessian is `O(‖x‖ ^ (p - 2))`.
* `inv_norm_le_norm_fderiv_fderiv_norm`: the second derivative of the norm is at least `‖x‖⁻¹`
  in operator norm when a nonzero direction is orthogonal to `x`.
* `norm_iteratedFDeriv_two_norm_rpow_sub_le`: for `p ≤ 3`, the Hessian changes by
  `O(‖a - b‖ ‖b‖ ^ (p - 3))` between points `a` and `b` with `2 ‖a - b‖ ≤ ‖b‖`.
* `iteratedFDeriv_two_norm_rpow_zero`, `norm_iteratedFDeriv_two_norm_rpow_le_of_two_lt`: for
  `p > 2` the Hessian vanishes at the origin, so the size bound holds everywhere.
* `holderWith_iteratedFDeriv_two_norm_rpow_two_add`: for `0 < α ≤ 1` the Hessian of
  `‖x‖ ^ (2 + α)` is `α`-Hölder on the whole space.
* `iteratedFDeriv_two_norm_rpow_smul_apply`: along a ray the radial second derivative is
  `p (p - 1) t ^ (p - 2)`.
* `not_holderOnWith_iteratedFDeriv_two_norm_rpow`: for `p > 2` the Hessian is not `β`-Hölder near
  the origin for any `β > p - 2`.
* `contDiffAt_of_eventuallyEq_comp_log_norm_sub_log_norm`: if a `Cⁿ` function agrees near `y ≠ 0`
  with `w(log ‖z‖) - log ‖z‖`, then `w` is `Cⁿ` at `log ‖y‖`.
* `laplacian_norm_rpow_of_ne`: the radial Laplacian formula
  `Δ ‖x‖^p = p (p + dim E - 2) ‖x‖^(p-2)` away from zero.
* `laplacian_norm_rpow_of_two_lt`: for `p > 2` the same formula holds at every point.
* `ContDiffAt.laplacian_comp_norm`: the Laplacian of a radial function,
  `Δ F(‖x‖) = F''(‖x‖) + (dim E - 1) F'(‖x‖) / ‖x‖` away from zero.
* `ContDiffAt.laplacian_comp_norm'`: the same for a radial function with values in a real normed
  space, for instance a complex-valued one.
* `laplacian_inner_mul_norm_rpow_of_ne`: the dipole formula
  `Δ (⟪a, x⟫ ‖x‖^p) = p (p + dim E) ⟪a, x⟫ ‖x‖^(p-2)` away from zero.
* `harmonicAt_norm_rpow_two_sub_finrank`, `harmonicAt_inner_mul_norm_rpow_neg_finrank`: the
  harmonic radial and dipole powers.
* `harmonicOnNhd_norm_sub_rpow_two_sub_finrank`: the radial power with a pole at `a` is harmonic
  away from `a`.
* `hasFDerivAt_log_norm_of_ne`, `laplacian_log_norm_of_ne`: the derivative and the Laplacian of
  `x ↦ log ‖x‖` away from zero.
* `norm_gradient_comp_log_norm_sub_log_norm`, `laplacian_comp_log_norm_sub_log_norm`: the norm of
  the gradient and the Laplacian of `x ↦ w(log ‖x‖) - log ‖x‖` away from zero.
* `exists_contDiff_eq_comp_log_norm_sub_log_norm`: a smooth function on `E` equal to
  `w(log ‖x‖) - log ‖x‖` outside a ball around the origin.
-/

public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace Laplacian Topology
open scoped RealInnerProductSpace ContDiff Gradient NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every real power of the norm is smooth away from the origin. -/
theorem contDiffAt_norm_rpow_of_ne {n : WithTop ℕ∞} (p : ℝ) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ n (fun y : E ↦ ‖y‖ ^ p) x :=
  (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.2 hx)

/-- Away from the origin, the derivative of `x ↦ ‖x‖ ^ p` is
`p ‖x‖ ^ (p - 2) ⟨x, ·⟩`.  Unlike Mathlib's `hasFDerivAt_norm_rpow`, this local form
allows every real exponent. -/
theorem hasFDerivAt_norm_rpow_of_ne (p : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖ ^ p) ((p * ‖x‖ ^ (p - 2)) • innerSL ℝ x) x := by
  apply HasStrictFDerivAt.hasFDerivAt
  convert (hasStrictFDerivAt_norm_sq x).rpow_const (p := p / 2) (by simp [hx]) using 0
  simp_rw [← Real.rpow_natCast_mul (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  ring_nf

/-- The Fréchet derivative of an arbitrary real power of the norm away from the origin. -/
theorem fderiv_norm_rpow_of_ne (p : ℝ) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (fun y : E ↦ ‖y‖ ^ p) x = (p * ‖x‖ ^ (p - 2)) • innerSL ℝ x :=
  (hasFDerivAt_norm_rpow_of_ne p hx).fderiv

/-- Away from the origin, the derivative of `x ↦ ‖x‖ ^ p` has norm `|p| ‖x‖ ^ (p - 1)`. -/
theorem norm_fderiv_norm_rpow_of_ne (p : ℝ) {x : E} (hx : x ≠ 0) :
    ‖fderiv ℝ (fun y : E ↦ ‖y‖ ^ p) x‖ = |p| * ‖x‖ ^ (p - 1) := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hp : p - 2 + 1 = p - 1 := by ring
  rw [fderiv_norm_rpow_of_ne p hx, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hx'.le _), mul_assoc, ← Real.rpow_add_one hx'.ne', hp]

/-- The norm of the classical derivative `p ‖x‖ ^ (p - 2) ⟨x, ·⟩` of `x ↦ ‖x‖ ^ p` is at most
`|p| ‖x‖ ^ (p - 1)`, with equality away from the origin (`norm_fderiv_norm_rpow_of_ne`). -/
theorem norm_rpow_smul_innerSL_le (p : ℝ) (x : E) :
    ‖(p * ‖x‖ ^ (p - 2)) • innerSL ℝ x‖ ≤ |p| * ‖x‖ ^ (p - 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [map_zero, smul_zero, norm_zero]
    positivity
  · rw [← fderiv_norm_rpow_of_ne p hx, norm_fderiv_norm_rpow_of_ne p hx]

/-- The Hessian of `x ↦ ‖x‖ ^ p` away from the origin, evaluated on two directions. -/
theorem iteratedFDeriv_two_norm_rpow_apply (p : ℝ) {x : E} (hx : x ≠ 0) (v w : E) :
    iteratedFDeriv ℝ 2 (fun y : E ↦ ‖y‖ ^ p) x ![v, w] =
      p * (p - 2) * ‖x‖ ^ (p - 4) * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ +
        p * ‖x‖ ^ (p - 2) * ⟪v, w⟫_ℝ := by
  have hne : ∀ᶠ y in nhds x, y ≠ 0 := eventually_ne_nhds hx
  have hfd : fderiv ℝ (fun y : E ↦ ‖y‖ ^ p) =ᶠ[nhds x]
      fun y ↦ (p * ‖y‖ ^ (p - 2)) • innerSL ℝ y := by
    filter_upwards [hne] with y hy
    exact fderiv_norm_rpow_of_ne p hy
  have hc : DifferentiableAt ℝ (fun y : E ↦ p * ‖y‖ ^ (p - 2)) x :=
    (hasFDerivAt_norm_rpow_of_ne (p - 2) hx).const_mul p |>.differentiableAt
  have hi : DifferentiableAt ℝ (innerSL ℝ : E → E →L[ℝ] ℝ) x :=
    (innerSL ℝ).differentiableAt
  rw [iteratedFDeriv_two_apply, hfd.fderiv_eq, fderiv_fun_smul hc hi]
  rw [((hasFDerivAt_norm_rpow_of_ne (p - 2) hx).const_mul p).fderiv]
  rw [(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).fderiv]
  -- `innerSL ℝ` is bundled as a conjugate-linear map, so this evaluation is not syntactically
  -- an instance of `innerSL_apply_apply`; it is stated separately rather than proved by `rfl`.
  have hinner : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) v w = ⟪v, w⟫_ℝ := innerSL_apply_apply (𝕜 := ℝ) v w
  simp only [Fin.isValue, Matrix.cons_val_zero, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, coe_innerSL_apply, smul_eq_mul,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hinner]
  ring_nf

variable [FiniteDimensional ℝ E]

/-- The Laplacian of a real power of the norm away from the origin is
`p (p + dim E - 2) ‖x‖ ^ (p - 2)`. -/
theorem laplacian_norm_rpow_of_ne (p : ℝ) {x : E} (hx : x ≠ 0) :
    Δ (fun y : E ↦ ‖y‖ ^ p) x =
      p * (p + Module.finrank ℝ E - 2) * ‖x‖ ^ (p - 2) := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis
    (fun y : E ↦ ‖y‖ ^ p) (stdOrthonormalBasis ℝ E)) x]
  simp_rw [iteratedFDeriv_two_norm_rpow_apply p hx]
  rw [Finset.sum_add_distrib]
  have hfirst :
      ∑ i, p * (p - 2) * ‖x‖ ^ (p - 4) * ⟪x, stdOrthonormalBasis ℝ E i⟫_ℝ *
          ⟪x, stdOrthonormalBasis ℝ E i⟫_ℝ =
        p * (p - 2) * ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 := by
    rw [← (stdOrthonormalBasis ℝ E).sum_sq_inner_left x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hfirst]
  simp_rw [real_inner_self_eq_norm_sq,
    (stdOrthonormalBasis ℝ E).orthonormal.norm_eq_one, one_pow]
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hrpow : ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 = ‖x‖ ^ (p - 2) := by
    calc
      ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 = ‖x‖ ^ (p - 4) * ‖x‖ ^ (2 : ℝ) := by
        rw [Real.rpow_two]
      _ = ‖x‖ ^ ((p - 4) + 2) := (Real.rpow_add hnorm _ _).symm
      _ = ‖x‖ ^ (p - 2) := by ring_nf
  rw [mul_assoc (p * (p - 2)), hrpow]
  ring

/-- The Laplacian of the dipole-type product `x ↦ ⟪a, x⟫ ‖x‖ ^ p` away from the origin is
`p (p + dim E) ⟪a, x⟫ ‖x‖ ^ (p - 2)`. -/
theorem laplacian_inner_mul_norm_rpow_of_ne (a : E) (p : ℝ) {x : E} (hx : x ≠ 0) :
    Δ (fun y : E ↦ ⟪a, y⟫_ℝ * ‖y‖ ^ p) x =
      p * (p + Module.finrank ℝ E) * ⟪a, x⟫_ℝ * ‖x‖ ^ (p - 2) := by
  have hℓd : ∀ y, HasFDerivAt (fun y : E ↦ ⟪a, y⟫_ℝ) (toDual ℝ E a) y :=
    fun y ↦ (toDual ℝ E a).hasFDerivAt
  have hℓ : ContDiffAt ℝ 2 (fun y : E ↦ ⟪a, y⟫_ℝ) x := (toDual ℝ E a).contDiff.contDiffAt
  have hg : ContDiffAt ℝ 2 (fun y : E ↦ ‖y‖ ^ p) x := contDiffAt_norm_rpow_of_ne p hx
  have hΔℓ : Δ (fun y : E ↦ ⟪a, y⟫_ℝ) x = 0 := congrFun (toDual ℝ E a : E →L[ℝ] ℝ).laplacian x
  rw [hℓ.laplacian_fun_mul hg, laplacian_norm_rpow_of_ne p hx, hΔℓ,
    (hasGradientAt_iff_hasFDerivAt.mpr (hℓd x)).gradient, inner_gradient_right, conj_trivial,
    fderiv_norm_rpow_of_ne p hx]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm x a]
  ring

/-- Away from the origin, `x ↦ ‖x‖ ^ (2 - dim E)` is harmonic. -/
theorem harmonicAt_norm_rpow_two_sub_finrank {x : E} (hx : x ≠ 0) :
    HarmonicAt (fun y : E ↦ ‖y‖ ^ (2 - Module.finrank ℝ E : ℝ)) x := by
  refine ⟨contDiffAt_norm_rpow_of_ne _ hx, ?_⟩
  filter_upwards [eventually_ne_nhds hx] with y hy
  rw [laplacian_norm_rpow_of_ne _ hy, Pi.zero_apply]
  ring

/-- Away from the origin, the dipole `x ↦ ⟪a, x⟫ ‖x‖ ^ (-dim E)` is harmonic. -/
theorem harmonicAt_inner_mul_norm_rpow_neg_finrank (a : E) {x : E} (hx : x ≠ 0) :
    HarmonicAt (fun y : E ↦ ⟪a, y⟫_ℝ * ‖y‖ ^ (-(Module.finrank ℝ E : ℝ))) x := by
  refine ⟨(toDual ℝ E a).contDiff.contDiffAt.mul (contDiffAt_norm_rpow_of_ne _ hx), ?_⟩
  filter_upwards [eventually_ne_nhds hx] with y hy
  rw [laplacian_inner_mul_norm_rpow_of_ne a _ hy, Pi.zero_apply]
  ring

end TauCeti

end
