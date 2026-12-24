/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
-- Modified copy of TauCeti/Analysis/Calculus/FDeriv/ContinuousLinearMap.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import TauCeti.Analysis.Normed.Operator.Bilinear

/-!
# Derivatives of continuous-linear-map applications

This file records a zero-value rule for differentiating the pointwise application of a varying
continuous linear map. At a zero of the vector-valued argument, the variation of the operator
contributes nothing to the derivative, so the operator-valued map need only be continuous. It also
records the derivative of the pairing `(x, φ) ↦ φ x` of a space with its continuous linear maps
(in particular with its continuous dual), the derivative of the application of a varying continuous
linear map to a fixed vector (or of a varying bilinear map to two fixed vectors, together with the
second derivative of the latter), the product rule for a varying bilinear map applied to two varying
vectors, and the fact that the derivative of a field of bilinear maps symmetric on a pair of vectors
preserves that symmetry. If an endomorphism field has locally constant square on a fixed vector, its
derivative anticommutes with its value on that vector; in particular each derivative of a family
squaring to `-1` anticommutes with it. A continuous linear map vanishing on a function near a point
(within a set of unique differentiability, or in a neighborhood) vanishes on its derivative there.
Finally, a family of continuous linear maps out of a finite-dimensional space has a derivative along
a filter, is differentiable within a set or at a point, or has a given scalar derivative within a
set or at a point, exactly when each of its evaluations does; this is how derivatives of families of
linear and bilinear maps are tested on vectors. Composing a family of continuous linear maps on the
left with a fixed one, or pulling back a family of bilinear maps along fixed trial maps, commutes
with scalar derivatives along any filter on seminormed spaces. An injective operator also recovers a
vanishing vector derivative when the position derivative and the derivative of the corresponding
affine expression vanish.

## Main declarations

* `HasFDerivWithinAt.clm_apply_of_eq_zero`: the derivative of `y ↦ c y (u y)` at a zero of
  `u`, assuming only continuity of `c`, on seminormed spaces.
* `TauCeti.hasFDerivAt_pairing`: the derivative of the evaluation pairing `(x, φ) ↦ φ x` of a
  seminormed space with its continuous linear maps, in particular with its continuous dual.
* `TauCeti.fderiv_clm_apply_const_apply`: the derivative of `y ↦ c y v` in the direction `w` is
  `Dc(w) v`, so its norm is at most `‖Dc‖ ‖v‖` (`TauCeti.norm_fderiv_clm_apply_const_le`);
  `TauCeti.fderiv_clm_apply_const_apply₂` is the form for fields of bilinear maps,
  and `TauCeti.fderiv_fderiv_clm_apply_const_apply₂` is its second-derivative analogue.
* `TauCeti.fderiv_bilin_apply`: the product rule for `y ↦ c y (A y) (B y)`.
* `HasDerivWithinAt.clm_apply_self`, `HasDerivAt.clm_apply_self`: the derivative of a
  time-dependent bilinear map evaluated along the diagonal of a curve when it is symmetric on the
  curve value and velocity.
* `TauCeti.clm_apply_fderivWithin_eq_zero`, `TauCeti.clm_apply_fderiv_eq_zero`: a continuous linear
  map that vanishes on `g` near a point (within a set of unique differentiability, or in a
  neighborhood) vanishes on the derivative of `g` there.
* `TauCeti.fderivWithin_apply_apply_comm`, `TauCeti.fderiv_apply_apply_comm`: the derivative,
  within a set of unique differentiability or not, of a field of bilinear maps that commutes on a
  pair of vectors near a point commutes on that pair there.
* `TauCeti.fderiv_apply_apply_eq_neg_of_eventually_const`,
  `TauCeti.fderiv_apply_apply_eq_neg_of_eventually_sq`: each derivative of a family of continuous
  linear maps whose square is locally constant on a vector (in particular, squaring to `-1`)
  anticommutes with its value there.
* `TauCeti.hasFDerivAtFilter_clm_apply`: a family of continuous linear maps out of a
  finite-dimensional space has a Fréchet derivative along a filter exactly when each evaluation
  does.
* `TauCeti.differentiableWithinAt_clm_apply`, `TauCeti.differentiableAt_clm_apply`,
  `TauCeti.hasDerivAtFilter_clm_apply`, `TauCeti.hasDerivWithinAt_clm_apply`,
  `TauCeti.hasDerivAt_clm_apply`, and their bilinear forms
  `TauCeti.differentiableWithinAt_clm_apply₂`, `TauCeti.differentiableAt_clm_apply₂`,
  `TauCeti.hasDerivWithinAt_clm_apply₂`, `TauCeti.hasDerivAt_clm_apply₂`: differentiability and
  scalar derivative criteria for families of linear and bilinear maps out of finite-dimensional
  spaces, tested on fixed vectors.
* `HasDerivAtFilter.const_clm_comp`, `HasDerivWithinAt.const_clm_comp`,
  `HasDerivAt.const_clm_comp`: composing a family of continuous linear maps on the left with a
  fixed continuous linear map composes its derivative with that map, on seminormed spaces.
* `HasDerivAtFilter.bilinearComp`, `HasDerivWithinAt.bilinearComp`, `HasDerivAt.bilinearComp`:
  pulling back a family of bilinear maps along fixed trial maps pulls back its derivative,
  including when the spaces are only seminormed.
* `TauCeti.deriv_eq_zero_of_injective_of_deriv_clm_apply_add_eq_zero`,
  `TauCeti.deriv_eq_zero_of_injective_of_deriv_clm_apply_eq_zero`,
  `TauCeti.deriv_eq_zero_of_apply_self_ne_zero_of_deriv_clm_apply_add_eq_zero`: recover a zero
  derivative through an injective (or diagonally nonvanishing) operator when its parameter
  derivative vanishes.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 6.30.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Asymptotics Filter Set
open scoped Topology

section Seminormed

variable {𝕜 E F G F' : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']

section BilinearComp

variable {V W : Type*}
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]
  {c : 𝕜 → V →L[𝕜] W →L[𝕜] F'} {c' : V →L[𝕜] W →L[𝕜] F'}

end BilinearComp

end Seminormed

namespace TauCeti

section TVS

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [ContinuousAdd G] [ContinuousSMul 𝕜 G]
  [T2Space G]

end TVS

section TVSDomain

variable {𝕜 E F F' G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Differentiating `y ↦ c y v` for a fixed vector `v` in the direction `w` gives the derivative
of `c` in the direction `w`, applied to `v`. -/
theorem fderiv_clm_apply_const_apply {c : E → F →L[𝕜] G} {x : E} (hc : DifferentiableAt 𝕜 c x)
    (v : F) (w : E) :
    fderiv 𝕜 (fun y ↦ c y v) x w = fderiv 𝕜 c x w v := by
  simpa [Function.comp_def] using
    congrArg (· w) ((ContinuousLinearMap.apply 𝕜 G v).fderiv_comp_left hc)

end TVSDomain

section SeminormedDomain

variable {𝕜 E F F' G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

end SeminormedDomain

section Normed

variable {𝕜 E F G F' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

section DerivEqZero

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]

end DerivEqZero

end Normed

section FiniteDimensional

variable {𝕜 F F' G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

end FiniteDimensional

end TauCeti

end
