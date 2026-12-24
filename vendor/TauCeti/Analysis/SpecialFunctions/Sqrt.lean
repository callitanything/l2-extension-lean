/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Fable 5, Claude Opus 4.8, Claude Opus 5
-/
-- Modified copy of TauCeti/Analysis/SpecialFunctions/Sqrt.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.MetricSpace.Holder

/-!
# Weighted square-root bounds, derivatives and regularity

This file records a weighted form `|√t - √s| max (√t) (√s) ^ γ ≤ |t - s| ^ ((1 + γ) / 2)` for
`0 ≤ γ ≤ 1` of the `1/2`-Hölder bound for the square root, the derivatives of `x ↦ √(x² + p)`,
`t ↦ √(f(t)² + g(t)²)` for `f`, `g` differentiable at the point, `x ↦ β x + √(x² + p)`,
`t ↦ t + √(t² + p)`, `y ↦ α / (β y + √(y² + c))` and `y ↦ √(a / y)`, that `1 / √(1 + f²)` is as
smooth as `f`, that `t ↦ √(1 + t²)` is smooth with explicit first two derivatives and graph
curvature, that `t ↦ δ √(1 + t²)` has slope at most `|δ|`, that the radial
profile `t ↦ ψ (√t) / (√t) ^ n` of a `C^k` function supported in `(0, ∞)` is `C^k`, and the
Gaussian normalization `√(4 / π) = 2 / √π`. The elementary square-root bounds, identities and
limits that need no `rpow`, `π`, or calculus are in `TauCeti.Analysis.Real.Sqrt`.

## Main results

* `Real.abs_sqrt_sub_sqrt_mul_max_rpow_le`: for `0 ≤ γ ≤ 1`, the weighted bound
  `|√t - √s| max (√t) (√s) ^ γ ≤ |t - s| ^ ((1 + γ) / 2)`.
* `ContDiff.inv_sqrt_one_add_sq`: `x ↦ 1 / √(1 + f(x)²)` is as smooth as `f`.
* `Real.contDiff_sqrt_one_add_sq`: `t ↦ √(1 + t²)` is smooth.
* `Real.abs_deriv_mul_sqrt_one_add_sq_le`: the slope of `t ↦ δ √(1 + t²)` is at most `|δ|`.
* `Real.contDiff_div_sqrt_pow`: if `ψ` is `C^k` with support in `(0, ∞)`, then
  `t ↦ ψ (√t) / (√t) ^ n` is `C^k`.
* `Real.hasDerivAt_sqrt_sq_add`, `Real.hasDerivAt_mul_add_sqrt_sq_add`: the derivatives of
  `x ↦ √(x² + p)` and `x ↦ β x + √(x² + p)` wherever `t² + p ≠ 0`.
* `HasDerivAt.sqrt_sq_add_sq`: if `f` and `g` have derivatives `f'` and `g'` at `x` and
  `f(x)² + g(x)² ≠ 0`, then `t ↦ √(f(t)² + g(t)²)` has derivative
  `(f(x) f' + g(x) g') / √(f(x)² + g(x)²)` at `x`.
* `Real.hasDerivAt_sqrt_one_add_sq`, `Real.iter_deriv_two_sqrt_one_add_sq`: the first and second
  derivatives `x / √(1 + x²)` and `(1 + x²)^{-3/2}` of `x ↦ √(1 + x²)`.
* `Real.curvature_sqrt_one_add_sq`: the curvature `w'' / (1 + w'²)^{3/2}` of the graph of
  `w(x) = √(1 + x²)` is `(1 + 2x²)^{-3/2}`.
* `Real.hasDerivAt_add_sqrt_sq_add`: the substitution `t ↦ t + √(t² + p)` has an explicit
  derivative wherever `t² + p > 0`.
* `Real.hasDerivAt_div_mul_add_sqrt_sq_add`: the function `y ↦ α / (β y + √(y² + c))` has an
  explicit derivative where `y² + c` and the denominator do not vanish.
* `Real.hasDerivAt_inv_sqrt_one_add`: the derivative of `r ↦ (√(1 + r))⁻¹` is
  `-((√(1 + r))⁻¹ / (2 (1 + r)))` where `1 + r ≠ 0`.
* `Real.hasDerivAt_sqrt_div`: the derivative of `y ↦ √(a / y)` wherever `y ≠ 0`.
* `Real.sqrt_mul_rpow`: `√(c b ^ y) = √c b ^ (y / 2)` for `0 ≤ b`.
* `TauCeti.sqrt_four_div_pi`: `√(4/π) = 2/√π`.

## References

`Real.hasDerivAt_add_sqrt_sq_add` is extracted from, and its proof adapted from, Jeremy Tan's
[Mathlib PR #34397](https://github.com/leanprover-community/mathlib4/pull/34397), commit
`376352b6e080265bc0380074baaf9aafa0b70a80`.

`Real.hasDerivAt_div_mul_add_sqrt_sq_add` is adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/ErrorFunctions/BoundsAsymptotics/ContinuedFractions.lean`.
-/

public section

open scoped Topology

namespace Real

/-- The radial profile `t ↦ ψ (√t) / (√t) ^ n` of a `C^k` function `ψ` supported in `(0, ∞)` is
`C^k`. -/
lemma contDiff_div_sqrt_pow {k : WithTop ℕ∞} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ k ψ)
    (hψs : tsupport ψ ⊆ Set.Ioi 0) (n : ℕ) : ContDiff ℝ k fun t ↦ ψ (√t) / (√t) ^ n := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : √t ∈ tsupport ψ
  · have ht0 : 0 < t := sqrt_pos.mp (hψs ht)
    exact ((hψ.contDiffAt.comp t (contDiffAt_sqrt ht0.ne')).div
      ((contDiffAt_sqrt ht0.ne').pow _) (pow_ne_zero _ (sqrt_pos.mpr ht0).ne'))
  · have hev : ∀ᶠ s in 𝓝 t, ψ (√s) / (√s) ^ n = 0 := by
      have : ∀ᶠ s in 𝓝 t, √s ∉ tsupport ψ :=
        continuous_sqrt.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport ψ).isOpen_compl.mem_nhds ht)
      filter_upwards [this] with s hs
      simp [image_eq_zero_of_notMem_tsupport hs]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev

end Real

namespace TauCeti

end TauCeti

end
