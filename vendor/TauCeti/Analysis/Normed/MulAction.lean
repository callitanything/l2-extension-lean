/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/MulAction.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.MulAction

/-!
# Norm scaling under scalar actions

A bounded scalar action by an element of norm at most one does not increase norms
(`TauCeti.norm_smul_le_of_norm_le_one`), and one by an element of norm at most `Δ / ‖x‖` sends
`x` into the closed ball of radius `Δ ≥ 0` (`TauCeti.norm_smul_le_of_norm_le_div`). Scaling a unit
vector by a nonnegative real `r` gives a vector of norm `r` (`TauCeti.norm_smul_of_mem_sphere`):
this is the norm of the point at radius `r` on a ray from the origin, as used in polar
coordinates. Scaling a vector of norm `s > 0` by a real `t > 1` gives a vector of norm greater than
`s` (`TauCeti.lt_norm_smul_of_norm_eq`).

If acting by `u` turns the weighted norm `‖e‖ * r` into `‖u • e‖ * s` for every `e`, then
acting by `u ^ n` turns `‖e‖ * r ^ n` into `‖u ^ n • e‖ * s ^ n`. Only a monoid action and a
real-valued norm are needed. With `s = 1` and `r = ‖u‖` this is the scaling law
`‖u ^ n • e‖ = ‖e‖ * ‖u‖ ^ n` for an element `u` by which acting scales every norm by `‖u‖`;
the weighted form also covers `s = 0`. For a family `u i` in a commutative monoid with weights
`s i` and `r i`, the monomial `uᵗ = ∏ᵢ u i ^ t i` scales weighted norms in the same way. The
one-step hypothesis holds for left multiplication by `u` whenever `‖u * x‖ = ‖u‖ * ‖x‖` for
every `x` and `‖u‖ * s = r`.

## Main results

* `TauCeti.norm_smul_le_of_norm_le_one`: `‖r • x‖ ≤ ‖x‖` whenever `‖r‖ ≤ 1`.
* `TauCeti.norm_smul_le_of_norm_le_div`: `‖r • x‖ ≤ Δ` whenever `0 ≤ Δ` and `‖r‖ ≤ Δ / ‖x‖`.
* `TauCeti.norm_smul_of_mem_sphere`: `‖r • u‖ = r` for `0 ≤ r` and `u` on the unit sphere.
* `TauCeti.lt_norm_smul_of_norm_eq`: `s < ‖t • x‖` for `‖x‖ = s > 0` and `1 < t`.
* `TauCeti.norm_smul_mul_of_norm_mul`: `‖u • e‖ * s = ‖e‖ * r` for left multiplication by `u`
  whenever `‖u * x‖ = ‖u‖ * ‖x‖` for every `x` and `‖u‖ * s = r`.
* `TauCeti.norm_pow_smul_mul_pow`: `‖u ^ n • e‖ * s ^ n = ‖e‖ * r ^ n` whenever
  `‖u • e‖ * s = ‖e‖ * r` for every `e`.
* `TauCeti.norm_finsuppProd_pow_smul_mul_finsuppProd`: `‖uᵗ • e‖ * sᵗ = ‖e‖ * rᵗ` whenever
  `‖u i • e‖ * s i = ‖e‖ * r i` for every `i` and `e`.
-/

public section

namespace TauCeti

/-- Scaling a unit vector by a nonnegative real `r` gives a vector of norm `r`. -/
theorem norm_smul_of_mem_sphere {E : Type*} [SeminormedAddGroup E] [SMul ℝ E]
    [NormSMulClass ℝ E] {r : ℝ} (hr : 0 ≤ r) (u : Metric.sphere (0 : E) 1) :
    ‖r • (u : E)‖ = r := by
  rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr]

end TauCeti
