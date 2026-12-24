/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/Calculus.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Derivatives in inner product spaces

## Complex derivatives of inner products

The inner product `⟪x, y⟫` of a complex inner product space is conjugate-linear in `x`, so the
inner product `⟪f w, g w⟫` of two holomorphic families is not holomorphic in general. It is
holomorphic when the first family is *antiholomorphic*, that is of the form `w ↦ f (conj w)` with
`f` holomorphic: the two conjugations cancel. This is the form in which inner products of analytic
families of vectors enter Stein's interpolation argument and the three-lines theorem.

## The radial map onto a ball

Mathlib's `OpenPartialHomeomorph.univUnitBall`, `x ↦ x / √(1 + ‖x‖²)`, maps a real inner product
space diffeomorphically onto its open unit ball, and `OpenPartialHomeomorph.univBall c r`,
`x ↦ c + r x / √(1 + ‖x‖²)`, is its rescaling onto the ball of radius `r` about `c`. Mathlib
proves that both are smooth; this file computes their derivatives. The first is
`v ↦ s v - s³ ⟪x, v⟫ x`, where `s = 1 / √(1 + ‖x‖²)`: a multiple `s` of the identity on the
orthogonal complement of `x`, multiplying `x` itself by `s³`. The second is `r` times the first.

## The second derivative of the squared norm

On a real inner product space the squared norm `x ↦ ‖x‖²` has constant second derivative
`2 • innerSL ℝ`, twice the inner product. For a subspace `K` with orthogonal projection `P`, the
squared norm `x ↦ ‖P x‖²` of the projection has derivative `v ↦ 2 ⟪P x, v⟫` and gradient `2 P x`.
For a symmetric `A`, the quadratic form `x ↦ ⟪A x, x⟫` has gradient `2 A x`.

## Scaled squared norms

On an inner product space over `ℝ` or `ℂ`, the functions `y ↦ (c / 2) ‖y‖²` are smooth, jointly in
`y` and a smooth coefficient `c`. They are the quadratic Hamiltonians of symplectic geometry.

## Phases of Fourier integrals under a change of variables

A change of variables `f` in a Fourier integral produces the phases `y ↦ ⟪f y, ζ⟫ - ⟪y, ξ⟫`. Their
derivative in a direction `v` is `⟪v, (Df(x))† ζ - ξ⟫`, and their derivatives of order at least one
are bounded by `‖ζ‖` times those of `f`, plus `‖ξ‖`.

## Differentiating a pulled-back metric

If a map `ψ` pulls a field of operators `G₂` back to `G₁`, in the sense that
`⟪G₁ y u, v⟫ = ⟪G₂ (ψ y) (Dψ(y) u), Dψ(y) v⟫` near `x`, then differentiating this identity expresses
`⟪DG₁(x) a b, c⟫` through `DG₂(ψ x)`, `Dψ(x)` and the second derivative `D²ψ(x)`. This is the
identity from which the second derivative of an isometry between two metrics is recovered.

## Main results

* `TauCeti.fderiv_inner_const_left`: the derivative of `y ↦ ⟪v, y⟫` is the constant map
  `innerSL 𝕜 v`.
* `TauCeti.norm_fderiv_norm_sq`: the derivative of the squared norm at `x` has norm `2 ‖x‖`.
* `TauCeti.not_bddAbove_range_norm_fderiv_norm_sq`: on a nontrivial space, the derivative of the
  squared norm is unbounded.
* `TauCeti.fderiv_fderiv_norm_sq`, `TauCeti.fderiv_fderiv_norm_sq_apply`: the second derivative
  of the squared norm is `2 • innerSL ℝ`, so it sends `(u, v)` to `2 ⟪u, v⟫`.
* `TauCeti.abs_fderiv_fderiv_norm_sq_apply_le`: hence `|D²(‖·‖²)(y)(u, v)| ≤ 2 ‖u‖ ‖v‖`.
* `Submodule.hasFDerivAt_norm_sq_starProjection`, `Submodule.hasGradientAt_norm_sq_starProjection`:
  the derivative `v ↦ 2 ⟪P x, v⟫` and the gradient `2 P x` of `x ↦ ‖P x‖²`.
* `LinearMap.IsSymmetric.hasGradientAt_inner_apply_self`: the gradient `2 A x` of `x ↦ ⟪A x, x⟫`
  for a symmetric `A`.
* `TauCeti.hasFDerivAt_one_sub_norm_sq`: the derivative of `1 - ‖·‖²` at `x` is
  `v ↦ -2 ⟪x, v⟫`.
* `TauCeti.fderiv_fderiv_one_sub_norm_sq_apply`: the second derivative of `1 - ‖·‖²` sends
  `(u, v)` to `-2 ⟪u, v⟫`.
* `TauCeti.hasFDerivAt_inner_snd_div_fst`: the derivative of the similarity variable
  `(t, x) ↦ ⟪ν, x⟫ / t` is `(τ, y) ↦ (⟪ν, y⟫ - (⟪ν, x⟫ / t) τ) / t`.
* `TauCeti.contDiff_div_two_mul_norm_sq`, `TauCeti.contDiff_uncurry_div_two_mul_norm_sq`: the
  scaled squared norms `(c / 2) ‖y‖²` are smooth, jointly in `y` and a smooth coefficient `c`.
* `TauCeti.fderiv_inner_sub_inner_apply`: the derivative of `y ↦ ⟪f y, ζ⟫ - ⟪y, ξ⟫` in the
  direction `v` is `⟪v, (Df(x))† ζ - ξ⟫`.
* `TauCeti.norm_iteratedFDeriv_succ_inner_sub_inner_le`: the bound on the derivatives of order at
  least one of `y ↦ ⟪f y, ζ⟫ - ⟪y, ξ⟫`.
* `HasDerivAt.inner_comp_conj`: if `f` has derivative `f'` at `conj z` and `g` has derivative `g'`
  at `z`, then `w ↦ ⟪f (conj w), g w⟫` has derivative `⟪f', g z⟫ + ⟪f (conj z), g'⟫` at `z`.
* `OpenPartialHomeomorph.hasFDerivAt_univUnitBall`: the derivative of the radial map onto the
  unit ball.
* `OpenPartialHomeomorph.hasFDerivAt_univBall`: the derivative of the radial map onto a ball of
  radius `r > 0`.
* `OpenPartialHomeomorph.fderiv_univBall_zero`: at the centre of its source, that derivative is
  `r • id`.
* `TauCeti.inner_fderiv_apply_eq_of_pullback`: the derivative of the pullback identity
  `⟪G₁ y u, v⟫ = ⟪G₂ (ψ y) (Dψ(y) u), Dψ(y) v⟫`.
-/

public section

open scoped InnerProductSpace ComplexConjugate RealInnerProductSpace InnerProduct

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The second derivative of the squared norm is twice the inner product:
`D²(‖·‖²)(y) = 2 • innerSL ℝ` at every point `y`. -/
theorem TauCeti.fderiv_fderiv_norm_sq (y : E) :
    fderiv ℝ (fderiv ℝ fun z : E ↦ ‖z‖ ^ 2) y = 2 • innerSL ℝ := by
  rw [fderiv_norm_sq]
  exact (2 • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).fderiv

/-- The second derivative of the squared norm is twice the inner product, evaluated:
`D²(‖·‖²)(y)(u, v) = 2 ⟪u, v⟫`. -/
theorem TauCeti.fderiv_fderiv_norm_sq_apply (y u v : E) :
    fderiv ℝ (fderiv ℝ (fun z : E ↦ ‖z‖ ^ 2)) y u v = 2 * inner ℝ u v := by
  rw [TauCeti.fderiv_fderiv_norm_sq]
  simp only [two_smul, add_apply]
  rw [innerSL_apply_apply]
  ring

section UnitBall

end UnitBall

section NormSq

namespace TauCeti

variable (𝕜 : Type*) {G X : Type*} [RCLike 𝕜] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}

include 𝕜

end TauCeti

end NormSq

section Phase

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

end TauCeti

end Phase

section Pullback

namespace TauCeti

open Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

end TauCeti

end Pullback
