/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/ContDiff/Differentiable.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Differentiability of `C^n` maps

Because `ContDiffWithinAt 𝕜 1 f s x` propagates to a `𝓝[insert x s] x`-neighborhood
(`ContDiffWithinAt.eventually`) and implies `DifferentiableWithinAt`, any map that is `C^n` at (or
within `s` at) `x` with `1 ≤ n` is differentiable near `x`. Lowering to order `1` first avoids the
`n ≠ ∞` restriction of `ContDiffAt.eventually`, so both `n = ∞` and `n = ω` are covered. On an
open set, the iterated derivatives of order `m < n` of a `C^n` map are differentiable.

Conversely, strict differentiability everywhere gives `C¹`: if `f` has strict derivative `f' x₀`
at `x₀`, then `f - f' x₀` is `ε`-Lipschitz near `x₀` for every `ε > 0`, so its derivative
`f' x - f' x₀` at every nearby point `x` has norm at most `ε`. Over `ℝ` or `ℂ`, a `C¹` map is
strictly differentiable everywhere (`ContDiffAt.hasStrictFDerivAt`), so for these fields the two
notions agree.

## Main declarations

* `ContDiffWithinAt.eventually_differentiableWithinAt`: `C^n` within `s` at `x` (`1 ≤ n`) implies
  `DifferentiableWithinAt` eventually in `𝓝[insert x s] x`.
* `ContDiffAt.eventually_differentiableAt`: `C^n` at `x` (`1 ≤ n`) implies `DifferentiableAt`
  eventually in `𝓝 x`.
* `ContDiffAt.differentiableAt_deriv_two`: the derivative of a function of one variable that is
  `C²` at `x` is differentiable at `x`.
* `ContDiffAt.continuousAt_deriv`: the derivative of a function of one variable that is `C^n` at
  `x`, with `n ≠ 0`, is continuous at `x`.
* `ContDiffOn.differentiableOn_iteratedFDeriv_of_isOpen`: a map `C^n` on an open set has
  differentiable iterated derivatives of order `m < n` there.
* `ContDiffOn.continuousOn_fderivWithin_of_inter`: the derivative within a set of unique
  differentiability `s` of a `C¹` map on `s ∩ O`, for `O` open, is continuous on `s ∩ O`.
* `ContDiffOn.exists_eventually_norm_fderiv_le`: a `C¹` map on a set of unique differentiability
  `s` has a locally bounded derivative at the interior points of `s`.
* `HasStrictFDerivAt.continuousAt_of_eventually_hasFDerivAt`: a derivative field that is the
  strict derivative at `x` is continuous at `x`.
* `TauCeti.contDiff_one_of_forall_hasStrictFDerivAt`: a map that is strictly differentiable at
  every point is `C¹`.
-/

public section

open scoped ContDiff Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ∞ω} {f : E → F} {s : Set E} {x : E}

/-- If `f` is `C^n` at `x` with `1 ≤ n`, then `f` is differentiable on a neighborhood of `x`. -/
theorem ContDiffAt.eventually_differentiableAt (hf : ContDiffAt 𝕜 n f x) (hn : 1 ≤ n) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y :=
  ((hf.of_le hn).eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt_one

namespace TauCeti

end TauCeti

end
