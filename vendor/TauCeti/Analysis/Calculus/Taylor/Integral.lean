/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/Taylor/Integral.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.Taylor

/-!
# Iterated derivatives along a line and multivariate Taylor remainders

Mathlib's `DifferentiableAt.deriv_comp_add_smul` computes the derivative of the restriction
`s ↦ f (x + s • y)` of a function to a line, and `map_add_eq_sum_add_integral_iteratedFDeriv`
expresses the Taylor remainder in integral form when the target space is complete.

This file records the higher derivatives of `s ↦ f (x + s • y)` for functions over any
nontrivially normed field, and deduces a norm bound on the multivariate Taylor remainder of any
order over `ℝ` without assuming completeness of the target space, by pairing the remainder with a
unit continuous linear functional via Hahn–Banach and applying the one-dimensional Lagrange
remainder bound `TauCeti.abs_sub_taylorWithinEval_le` along the segment `[0, 1]`.

## Main results

* `DifferentiableAt.hasDerivAt_deriv_comp_add_smul`: if `f` is differentiable near `x + t • y`
  and `fderiv 𝕜 f` is differentiable at `x + t • y`, then the derivative of
  `s ↦ f (x + s • y)` has derivative `fderiv 𝕜 (fderiv 𝕜 f) (x + t • y) y y` at `t`.
* `ContDiffAt.deriv_deriv_comp_add_smul` and `ContDiffAt.deriv_deriv_deriv_comp_add_smul`: the
  second and third derivatives of `s ↦ f (x + s • y)` at `t` in curried `fderiv` form.
* `TauCeti.deriv_deriv_quadratic_add_line`: adding `c / 2 * t ^ 2` to an affine-line
  restriction adds `c` to its second derivative at zero.
* `ContDiffAt.iteratedDeriv_comp_add_smul`: the `n`-th derivative of `s ↦ f (x + s • y)` at `t`
  is `iteratedFDeriv 𝕜 n f (x + t • y) (fun _ ↦ y)`.
* `TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le`: Taylor's remainder bound of order `n` along a
  segment `[x, x + y]` between arbitrary real normed spaces.
* `TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le_of_norm_sub_le`: for a complete target, the
  order-`(m + 1)` Taylor remainder along `[x, x + y]` is at most `B / (m + 1)!` when the top
  derivative applied to `y` stays within `B` of its value at `x`, by the integral form of the
  remainder.
* `TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le_of_holderWith`: for a `C^n` map whose `n`-th
  derivative is `α`-Hölder with constant `C`, the order-`n` Taylor remainder is at most
  `C ‖y‖ ^ (n + α) / n!`, for an arbitrary target space, by pairing with a unit functional.
* `ContDiffAt.isBigO_sub_sum_iteratedFDeriv` and `ContDiffAt.isBigO_sub_taylor_three`: asymptotic
  `O(‖x' - x‖ ^ (n + 1))` and third-order `O(‖x' - x‖ ^ 4)` Taylor expansions at a point.
-/

public section

open scoped ContDiff Nat NNReal Topology

section LineDerivatives

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : E → F} {x y : E} {t : 𝕜}

/-- If `f` is differentiable near `x + t • y` and `fderiv 𝕜 f` is differentiable at
`x + t • y`, then the derivative of the restriction `s ↦ f (x + s • y)` of `f` to a line has
derivative the diagonal Hessian entry `fderiv 𝕜 (fderiv 𝕜 f) (x + t • y) y y` at `t`. -/
theorem DifferentiableAt.hasDerivAt_deriv_comp_add_smul
    (hf' : DifferentiableAt 𝕜 (fderiv 𝕜 f) (x + t • y))
    (hf : ∀ᶠ z in 𝓝 (x + t • y), DifferentiableAt 𝕜 f z) :
    HasDerivAt (deriv fun s : 𝕜 => f (x + s • y)) (fderiv 𝕜 (fderiv 𝕜 f) (x + t • y) y y) t := by
  have hline : HasDerivAt (fun s : 𝕜 => x + s • y) y t := by
    simpa using ((hasDerivAt_id t).smul_const y).const_add x
  have hev : (fun s => fderiv 𝕜 f (x + s • y) y) =ᶠ[𝓝 t] deriv fun s : 𝕜 => f (x + s • y) := by
    filter_upwards [hline.continuousAt.tendsto.eventually hf] with s hs
    exact hs.deriv_comp_add_smul.symm
  simpa using ((hf'.hasFDerivAt.comp_hasDerivAt t hline).clm_apply
    (hasDerivAt_const t y)).congr_of_eventuallyEq hev.symm

end LineDerivatives

section QuadraticLine

open Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end QuadraticLine

section RemainderBound

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end RemainderBound

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end TauCeti
