/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/SpecificLimits/Normed.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Sqrt

/-!
# Geometric series and affine error bounds in normed spaces

The norms of the powers of an element in the open unit ball form a summable series, even when
the seminorm is not normalized. The same holds after multiplication by bounded coefficients.
Completeness then gives summability in the ring itself. A double series dominated in norm by
a product of two nonnegative geometric sequences with ratios less than one is absolutely
summable (`TauCeti.summable_norm_of_norm_le_mul_pow_mul_pow`). In a complete seminormed group, a
sequence whose consecutive norms shrink by factors `C ρᵏ` with `ρ < 1` is summable, by the ratio
test. In any seminormed ring, the shifted polynomial-geometric terms `(n + c) ^ k * r ^ n` tend to
zero whenever `‖r‖ < 1`, which absorbs polynomial growth after shifting an index; under the same
hypothesis `‖r‖ < 1`, in any normed ring with summable geometric series, the series
`∑ (n + c) ^ k * r ^ n` is summable. Summability of `∑ n * f n * r ^ n` and `∑ f n * r ^ n`
yields summability of `∑ (n + 1) * f n * r ^ (n + 1)`. On the closed unit ball away from `1`, the
geometric partial sums are bounded by `2 / ‖x - 1‖`, so over a real normed division algebra the
Cesàro means `N⁻¹ ∑_{i < N} xⁱ` of the geometric sequence tend to zero. **Dirichlet's test**
holds for coefficients of bounded variation tending to zero: their products with a sequence of
bounded partial sums have Cauchy partial sums.
An eventual affine error recursion `‖xᵢ₊₁ - x₀‖ ≤ q ‖xᵢ - x₀‖ + c`, with `0 ≤ q < 1`,
bounds the limiting error by `limsup ‖xᵢ - x₀‖ ≤ c / (1 - q)`.
For convergent weighted series, `norm_sub_sum_Icc_smul_le_of_tendsto` uses the finite Abel
inequality `norm_sum_Ioc_smul_le` to bound the tail after `K` terms by `2 B w (K + 1)`.

In a normed division ring, a geometric series indexed by positive integers sums to `r / (1 - r)`
for `‖r‖ < 1`.

Over a normed field, the evaluations below specialize Mathlib's binomial geometric-series
formula to linear and quadratic coefficients, without requiring completeness or an ultrametric
norm; the affine case `∑ (a k + b) xᵏ` holds more generally in a normed division ring. A power
series with coefficients `a, b, c, c, …` sums to `a + b z + c z² / (1 - z)`
(`TauCeti.hasSum_mul_pow_of_eq_add_two`).
Finite products of geometric series converge unconditionally over all exponent vectors,
giving the product Cauchy kernel expansion. Over a complete normed field, the Lambert series
`∑_{n ≥ 1} f(qⁿw)` is the power series `∑_{k ≥ 1} c(k - 1) qᵏ wᵏ / (1 - qᵏ)` in `w` for every
power series `f(z) = ∑_{k ≥ 0} c(k) z^(k + 1)` whose coefficients grow slowly enough. This applies
to `z / (1 - z)²`, `z² / (1 - z)³` and `z / (1 - z)³`, whose coefficients are binomial.

The geometric weights `(1 - q) qᵏ` sum to `1` and have mean `q / (1 - q)`, so over a normed
field they average an affine function `c k + B` of `k` to `c q / (1 - q) + B`. For `‖d‖ > 1` the
shifted series `∑ₘ C d⁻⁽ᵐ⁺¹⁾` sums to `C / (d - 1)`, the bound behind Tate's limit.

A quadratic exponent outgrows the factorial: `aⁿ γ^{n (n - 1) / 2} / n! → ∞` for `a > 0` and
`γ > 1` (`TauCeti.tendsto_pow_mul_pow_choose_two_div_factorial_atTop`).
This result is adapted from B. Braams, `lean-MSSS` (<https://github.com/bjbraams/lean-MSSS>),
file `MSSS/GibbsPointProcesses/Finite.lean`,
`tsum_ofReal_mul_pow_quadratic_div_factorial_eq_top`.

Dirichlet's test `Filter.Tendsto.cauchySeq_series_smul_of_summable_norm_sub` is adapted from the
lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Hypergeometric/AnalyticProperties.lean`, where it is
`exists_tendsto_sum_mul_of_bdd_variation`.

## Main results

* `TauCeti.limsup_norm_le_of_refinement_bound`: the limiting error of an eventual affine
  error recursion with `0 ≤ q < 1` is at most `c / (1 - q)`.
-/

public section

namespace TauCeti

section SummationByParts

open Finset

variable {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] [IsBoundedSMul ℝ E]

end SummationByParts

variable {K : Type*} [NormedField K]

/-- The product of finitely many geometric series, indexed by all exponent vectors.
The index type may be empty. -/
theorem hasSum_prod_geometric_of_norm_lt_one {𝕜 ι : Type*} [NormedField 𝕜]
    [Fintype ι] {r : ι → 𝕜} (hr : ∀ i, ‖r i‖ < 1) :
    HasSum (fun α : ι → ℕ ↦ ∏ i, r i ^ α i) (∏ i, (1 - r i)⁻¹) :=
  hasSum_prod_of_summable_norm (fun i ↦ hasSum_geometric_of_norm_lt_one (hr i)) fun i ↦ by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hr i)

/-- A finite product of shifted reciprocal kernels expands into geometric series whenever
in each coordinate the displacement has smaller norm than the denominator. -/
theorem hasSum_prod_geometric_div {𝕜 ι : Type*} [NormedField 𝕜] [Fintype ι]
    {z w : ι → 𝕜} (hw : ∀ i, ‖w i‖ < ‖z i‖) :
    HasSum (fun α : ι → ℕ ↦ ∏ i, (w i / z i) ^ α i / z i)
      (∏ i, (z i - w i)⁻¹) := by
  have hne (i) : z i ≠ 0 := norm_ne_zero_iff.mp
    ((norm_nonneg _).trans_lt (hw i)).ne'
  have hg := hasSum_prod_geometric_of_norm_lt_one (r := fun i ↦ w i / z i)
    (fun i ↦ by rw [norm_div]; exact (div_lt_one (norm_pos_iff.mpr (hne i))).mpr (hw i))
  have heq (i) : (1 - w i / z i)⁻¹ / z i = (z i - w i)⁻¹ := by
    field_simp [hne i]
  convert hg.mul_right (∏ i, (z i)⁻¹) using 1
  · ext α
    simp only [← Finset.prod_mul_distrib, div_eq_mul_inv]
  · simp only [← Finset.prod_mul_distrib, ← div_eq_mul_inv, heq]

variable [CompleteSpace K]

end TauCeti

end
