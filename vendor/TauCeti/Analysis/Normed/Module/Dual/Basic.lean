/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Module/Dual/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.LinearAlgebra.Determinant

/-!
# Norm bounds and real parts of continuous linear functionals

For a continuous linear functional `f` on a seminormed space over `RCLike` scalars and a radius
`0 ≤ r`, the upper bounds of `re ∘ f` on `closedBall x r` are exactly the reals that are at least
`re (f x) + r * ‖f‖`. Hahn–Banach separation arguments use this to turn a separating real-part
bound on a ball into a bound on the norm of the separating functional. On an open ball of positive
radius the strict bound `re ∘ f < u` holds exactly when `re (f x) < u` and
`re (f x) + r * ‖f‖ ≤ u`. Similarly, for `0 ≤ r`
the real part of `f` exceeds `r * ‖x‖` at some point `x` if and only if `r < ‖f‖`; hence below
`‖f‖` the real part of `f` exceeds any given value on the closed unit ball, and vectors of the
unit ball that almost norm the terms of a family `fᵢ → f`, with errors tending to `0`, almost
norm `f`. Applying `re_apply_add_mul_norm_le_iff` on unit balls of two factors gives the `ℓ¹`
norm identity `‖Ψ ∘ inl‖ + ‖Ψ ∘ inr‖ = ‖Ψ‖` on `ℓ^∞` products `E × F`.

Rotating a vector by a unit scalar turns `f x` into the nonnegative real `‖f x‖`. So a
functional attains its norm on the closed unit ball exactly when its real part takes the value
`‖f‖` there, and exactly when its real part has a maximum there. Real parts of functionals also
commute with real-weighted series of a bounded family.

For `0 < c`, the scaled Fenchel–Young inequality `2 re (f x) ≤ ‖f‖ ^ 2 / c + c ‖x‖ ^ 2` bounds the
real part of `f` at every point, and it determines the dual norm: `‖f‖ ^ 2 / c` is the supremum of
`2 re (f x) - c ‖x‖ ^ 2` over all `x`.

A real functional with a quadratic lower bound at a vector gives the corresponding lower
bound on its dual norm (`ContinuousLinearMap.mul_norm_le_norm_of_mul_sq_le`).

## Main results

* `StrongDual.re_apply_add_mul_norm_le_iff`: for `0 ≤ r`, the real part of a functional is at
  most `u` on `closedBall x r` if and only if its value at the centre plus the radius times its
  norm is at most `u`.
* `StrongDual.re_apply_lt_and_add_mul_norm_le_iff`: for `0 < r`, the real part of a functional is
  less than `u` on `ball x r` if and only if `re (f x) < u` and `re (f x) + r * ‖f‖ ≤ u`.
* `StrongDual.exists_mul_norm_lt_re_apply_iff`: for `0 ≤ r`, the real part of `f` exceeds
  `r * ‖x‖` at some point `x` if and only if `r < ‖f‖`.
* `StrongDual.exists_norm_le_one_lt_re_apply`: below the norm of a functional, its real part
  exceeds any given value somewhere on the closed unit ball.
* `StrongDual.tendsto_re_apply_of_tendsto`: if `fᵢ → f` along a filter and unit vectors `xᵢ`
  almost norm `fᵢ` with errors tending to `0`, then `re (f xᵢ) → ‖f‖`.
* `StrongDual.norm_apply_le_of_norm_le_one`, `StrongDual.re_apply_le_norm_of_norm_le_one`: a
  functional of norm at most `1` bounds its values, and their real parts, by the norm.
* `StrongDual.norm_comp_inl_add_norm_comp_inr`: on `E × F` over `RCLike` scalars, the operator
  norm of `Ψ` equals the sum of the norms of its restrictions `Ψ.comp (.inl 𝕜 E F)` and
  `Ψ.comp (.inr 𝕜 E F)`.
* `StrongDual.exists_norm_le_one_re_apply_eq_norm_iff`,
  `StrongDual.exists_isMaxOn_re_apply_closedBall_iff`: a functional attains its norm on the
  closed unit ball exactly when its real part takes the value `‖f‖`, or has a maximum, there.
* `StrongDual.hasSum_mul_re_apply`: the real part of a functional applied to a real-weighted
  series of a bounded family.
* `StrongDual.two_mul_re_apply_le`: the scaled Fenchel–Young inequality.
* `StrongDual.sq_norm_div_le_of_forall`: an upper bound on `2 re (f x) - c ‖x‖ ^ 2` for all `x`
  bounds `‖f‖ ^ 2 / c`.
-/

public section

open Filter Metric RCLike
open scoped Topology

variable {𝕜 E F : Type*}

namespace StrongDual

variable [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The real part of a continuous linear functional `f` is at most `u` on the closed ball of
radius `r ≥ 0` about `x` if and only if `re (f x) + r * ‖f‖ ≤ u`. Thus `re (f x) + r * ‖f‖` is
the least upper bound of `re ∘ f` on that ball. -/
theorem re_apply_add_mul_norm_le_iff {f : StrongDual 𝕜 E} {x : E} {r u : ℝ} (hr : 0 ≤ r) :
    re (f x) + r * ‖f‖ ≤ u ↔ ∀ y ∈ closedBall x r, re (f y) ≤ u := by
  refine ⟨fun hu y hy ↦ ?_, fun h ↦ ?_⟩
  · -- `re (f (y - x)) ≤ ‖f‖ * ‖y - x‖ ≤ ‖f‖ * r`, and `f y = f x + f (y - x)`.
    have hyx : re (f (y - x)) ≤ ‖f‖ * r :=
      (re_le_norm _).trans <| (f.le_opNorm _).trans <|
        mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hy) (norm_nonneg f)
    rw [map_sub, map_sub] at hyx
    linarith
  have hx : re (f x) ≤ u := h x (mem_closedBall_self hr)
  rcases hr.eq_or_lt with rfl | hr
  · simpa using hx
  suffices ‖f‖ ≤ (u - re (f x)) / r by
    rw [le_div_iff₀ hr] at this
    linarith
  refine f.opNorm_le_bound' (div_nonneg (sub_nonneg.2 hx) hr.le) fun z hz ↦ ?_
  have hz : 0 < ‖z‖ := (norm_nonneg z).lt_of_ne' hz
  -- Rotate `z` so that `f` takes a nonnegative real value on it, and rescale it to norm `r`.
  obtain ⟨a, ha, hfz⟩ := exists_norm_eq_mul_self (f z)
  have hy := h (x + ((r / ‖z‖ : ℝ) : 𝕜) • a • z) <| by
    simp [dist_eq_norm, norm_smul, ha, abs_of_pos hr, hz.ne']
  simp only [map_add, map_smul, smul_eq_mul, ← hfz, ← ofReal_mul, ofReal_re] at hy
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  field_simp at hy
  nlinarith

/-- For `0 ≤ r`, the real part of `f` exceeds `r * ‖x‖` at some point `x` if and only if
`r < ‖f‖`. -/
theorem exists_mul_norm_lt_re_apply_iff (f : StrongDual 𝕜 E) {r : ℝ} (hr₀ : 0 ≤ r) :
    (∃ x, r * ‖x‖ < re (f x)) ↔ r < ‖f‖ := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hr ↦ ?_⟩
  · -- `r * ‖x‖ < re (f x) ≤ ‖f‖ * ‖x‖`.
    exact lt_of_mul_lt_mul_right (hx.trans_le ((re_le_norm _).trans (f.le_opNorm x)))
      (norm_nonneg x)
  obtain ⟨x, hx⟩ := f.exists_mul_lt_of_lt_opNorm hr₀ hr
  -- Rotate `x` so that `f` takes the nonnegative real value `‖f x‖` on it.
  obtain ⟨a, ha, hax⟩ := exists_norm_eq_mul_self (f x)
  refine ⟨a • x, ?_⟩
  rw [map_smul, smul_eq_mul, ← hax, ofReal_re, norm_smul, ha, one_mul]
  exact hx

/-- Below the norm of a functional, its real part exceeds any given value at a point of the
closed unit ball. -/
theorem exists_norm_le_one_lt_re_apply (f : StrongDual 𝕜 E) {r : ℝ} (hr : r < ‖f‖) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ r < re (f x) := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact ⟨0, by simp, by simpa using hr0⟩
  obtain ⟨x, hx⟩ := (f.exists_mul_norm_lt_re_apply_iff hr0).2 hr
  have hxpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne fun h ↦ by
    have := (re_le_norm (f x)).trans (f.le_opNorm x)
    rw [← h, mul_zero] at this hx
    linarith
  refine ⟨((‖x‖⁻¹ : ℝ) : 𝕜) • x, ?_, ?_⟩
  · rw [norm_smul, norm_ofReal, abs_of_pos (inv_pos.2 hxpos), inv_mul_cancel₀ hxpos.ne']
  · rw [map_smul, smul_eq_mul, re_ofReal_mul, lt_inv_mul_iff₀ hxpos, mul_comm]
    exact hx

end StrongDual

namespace ContinuousLinearMap

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

end ContinuousLinearMap
