/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/SpecialFunctions/Pow/Real.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Holder

/-!
# Real powers

A finite weighted sum of real powers is positive when the weights are nonnegative with
positive total mass and the entries at positive weights are positive. Entries at zero weights
are unrestricted.

The inverse square root is the real power with exponent `-1/2`: `(√x)⁻¹ = x ^ (-1 / 2)`. Like
Mathlib's `Real.sqrt_eq_rpow`, this holds for every real `x`. For `x < 0` both sides vanish: the
square root is `0`, and `x ^ y = exp (log x * y) * cos (y * π)` has the factor `cos (-π / 2) = 0`.
This is the form in which a kernel `1 / √d` is compared with the singular powers `|x - c| ^ (-1/2)`.
For `0 ≤ t`, its natural powers are `(√t)⁻¹ ^ n = t ^ (-n/2)`, the factor of a parabolic scaling,
and likewise its real powers are `(√t)⁻¹ ^ x = t ^ (-x/2)`.
Splitting `1 - x² = (1 - x) (1 + x)` gives `(1 - x) (1 - x²)^(-1/2) = √(1 - x) / √(1 + x)`,
again for every real `x`.

Eventually along a filter on which `x` is positive, the power `x ^ q` is `exp (q * log x)`. This is
the form in which power weights `x ^ q` are compared with exponential tilting weights.
In particular the two-ended power weight is a hyperbolic cosine of the logarithm:
`x ^ p + x ^ (-p) = 2 cosh (p log x)` for `0 < x`, that is, `e^{py} + e^{-py} = 2 cosh (p y)` at
`x = e^y`.

The square root of a natural power of a nonnegative real is the real power with half the exponent:
`√(x ^ n) = x ^ (n / 2)`. This is the form in which a determinant `det (c • G) = c ^ n det G` of
an `n × n` matrix contributes to a volume density `√(det G)`.

In particular `x ^ (3 / 2) = x * √x`.

A real power of a nonnegative base can also be written as a power of its square:
`(x ^ 2) ^ (s / 2) = x ^ s`, and as the square of a power: `(x ^ (s / 2)) ^ 2 = x ^ s`.

For `i < d`, comparing the `(d - i)`-th root `x ^ (1 / (d - i))` with `y` is comparing `x` with
the natural power `y ^ (d - i)`, the form in which spectral values of polynomials are bounded.
For `0 ≤ X`, a lower bound `X ^ (1 / J) ≤ x` by a root gives `X ^ (s / J) ≤ x ^ s` for every
`s ≥ 0`.

For `n ≠ 0`, the `n`-th power of `x ^ (1 - 1/n)` is `x ^ (n - 1)` for nonnegative `x`, the form in
which the volume factor `V ^ (1 - 1/n)` of an isoperimetric inequality is raised to the `n`-th
power.
For `n ≠ 0` and nonnegative `x`, a bound `n * x ^ (1 / n) ≤ t` on an `n`-th root gives
`x ≤ (t / n) ^ n`, the power form of an arithmetic-geometric mean inequality.

Rescaling a power law: if `X ≤ N` and `C = C₀ N / R ^ α / 2`, then `C₀ (r / R) ^ α X ≤ 2 (C r ^ α)`
for `r ≥ 0`, `R > 0` and `C₀ ≥ 0`.

A natural power `b ^ n` with `1 ≤ b` and `n ≤ δ r` is at most `(b ^ δ) ^ r`, which turns a degree
bound with a real factor `δ` into a bound by an `r`-th power.

For a positive base `a`, the real powers `(a ^ (n + 1)) ^ B` and `(a ^ n) ^ C` multiply to
`a ^ B * (a ^ (B + C)) ^ n`, a geometric term in `n`. This is how dyadic annuli are summed against
a geometric series.
For `1 ≤ b`, moving the exponent of `b ^ (s y)` to `s x` with `|x - y| ≤ L` costs at most the
factor `b ^ (|s| L)`. This compares dyadic weights `2 ^ (s j)` and `2 ^ (s k)` at nearby indices.
For `1 ≤ b`, `s ≤ 0` and `y ≤ x`, `b ^ (s x) b ^ (-s y) = b ^ (s (x - y)) ≤ 1`: a weight of
nonpositive regularity at a larger index absorbs the inverse weight at a smaller one.
For `0 < b` the weights cancel exactly: `b ^ (-s x) b ^ (s x) = 1`.
For `0 < x`, exponents add along a chain, `x ^ (b - a) x ^ (c - b) = x ^ (c - a)`, and a natural
power `x ^ (n - j)` with `j ≤ n` enters such a chain as the real power `x ^ ((n : ℝ) - j)`. This
is the bookkeeping of the diameter powers `h ^ (j - n/p)` in scaled Sobolev estimates.
For `0 < x` and natural numbers `a ≤ b`, `(x ^ a / x ^ b) ^ M = x ^ (-(M |b - a|))`, the form of the
off-diagonal decay `2 ^ (-M |j - k|)` between dyadic indices `j` and `k`.

The geometric weight `(b ^ (-s)) ^ d` cancels the excess of the dyadic weight `b ^ (s (d + k))`
over `b ^ (s k)`, which is how the pieces of higher index are summed against a geometric series.
For `0 ≤ x`, the real powers `((x ^ n)⁻¹) ^ r = (x ^ (-r)) ^ n` of the dyadic weights `2^{-n}`
are likewise geometric in `n`.

If `0 ≤ x`, `x ≤ R` and `x⁻¹ ≤ R`, then `x ^ a ≤ R ^ |a|` for every real `a`. This bounds
powers of a level confined to an interval bounded away from zero. At `x = 0`, where `0⁻¹ = 0`,
the hypotheses reduce to `0 ≤ R`.

A power `x ^ y` of a nonnegative real with exponent `0 ≤ y ≤ 1` is at most `1 + x`, which bounds
the fractional powers `T ^ (α / 2)` and `√T` of a time horizon uniformly by `1 + T`.

A positive power `x ↦ x ^ a` maps the open unit interval onto itself, with inverse `y ↦ y ^ a⁻¹`.
This is the image needed when a change of variables `y = x ^ a` is performed on `(0, 1)`.

A real number whose natural powers grow at most polynomially, `r ^ n ≤ C * (1 + n) ^ s` for all
`n`, is at most `1`. This is how a spectral radius bound is read off from polynomially growing
norms, as for the monomials of a weighted Sobolev algebra.
Likewise, if `n ^ b ≤ C * n ^ a` for every natural number `n`, then `b ≤ a`; this is how a
power-law exponent is read off from testing an inequality on `n` copies of one vector.
If `c ^ e` is bounded for all `c > 0`, then `e = 0`; this is how a scaling argument pins an
exponent.

On `(0, ∞)` every real power `u ↦ u ^ t` is quasiconvex, being monotone for `t ≥ 0` and antitone
for `t ≤ 0`.
On the whole real line, the positive part raised to a power, `t ↦ (max t 0) ^ q`, is monotone for
`0 ≤ q` and convex for `1 ≤ q`.

A two-sided real exponential with positive decay rate is little-o of every real power of
`|x|` outside compact subsets of the real line.

On a seminormed group, the truncated cusp `x ↦ min (‖x‖ ^ a) 1` is bounded by `1`.
On a normed group and for `x ≠ 0`, the truncated power `y ↦ max ‖x‖ ‖y‖ ^ p` is positive and
continuous.

A positive real raised to a finitely supported sum of exponents is the product of the powers:
`a ^ (∑ᶠ i, f i) = ∏ᶠ i, a ^ f i`, the `finsum` form of `Real.rpow_sum_of_pos`.
Likewise a real power of a finitely supported product of nonnegative reals is the product of the
powers: `(∏ᶠ i, f i) ^ r = ∏ᶠ i, f i ^ r`.

An exponential upper bound on a nonnegative base passes to its nonnegative real powers: if
`0 ≤ A ≤ e^{-t}` and `0 ≤ c`, then `A ^ c ≤ e^{-c t}`. This is how a bound `|q| ≤ e^{-t}` on a
nome is turned into bounds on the fractional powers `|q| ^ c` in a product estimate.

A nonnegative factor splits off a real power of any real number, including a negative one:
`(a t) ^ z = a ^ z t ^ z` for `0 ≤ a`. For `t < 0` both sides carry the factor `cos (z π)`. This is
the form in which a positive rescaling is pulled out of a power without a sign hypothesis.

A common nonnegative factor comes out of a product of two real powers whose exponents sum to `1`:
`(t x) ^ a (t y) ^ b = t x ^ a y ^ b` for `0 ≤ t` and `a + b = 1`, with no condition on the signs
of `x`, `y`, `a` and `b`. For nonnegative bases and weights this is the homogeneity of the
two-point weighted geometric mean, and it is how a common factor is pulled out of the bound
`A ^ (1 - θ) B ^ θ` produced by an interpolation argument.
The powers `N ^ β₀` and `N ^ β₁` of a nonnegative base in such a bound recombine as
`(N ^ β₀) ^ a (N ^ β₁) ^ b = N ^ (β₀ a + β₁ b)` when that exponent is nonzero, typically `N` itself
when the boundary exponents interpolate to `1`.

A bound `s ^ p u ≤ M` with `s, u ≥ 0` splits as `s ^ (p θ) u ≤ M ^ θ u ^ (1 - θ)` for every
`θ ≥ 0`. This trades part of a power of a cutoff for a power of its maximum.

For nonnegative `a`, `C`, `I` and `q > 0`, a bound `a ≤ C * I ^ (1 / q)` is equivalent to its
`q`-th power `a ^ q ≤ C ^ q * I`. This is how a domination estimate by an `L^q` norm is compared
with the corresponding integral of `q`-th powers.

## Main results

* `Real.sum_mul_rpow_nonneg` and `Real.sum_mul_rpow_pos`: nonnegativity and positivity of
  finite weighted real-power sums on positive-weight support.
* `Real.prod_rpow_le_rpow_sum`: for `0 ≤ p` and exponents of either sign,
  `∏ j ∈ s, p ^ r j ≤ p ^ ∑ j ∈ s, r j`, the finite form of `Real.le_rpow_add`; for `0 < p` it is
  the equality `Real.rpow_sum_of_pos`. Adapted from Tau Ceti PR #49183 by sqrt-of-2.

* `Real.inv_sqrt_eq_rpow`: `(√x)⁻¹ = x ^ (-1 / 2)` for every real `x`.
* `Real.inv_sqrt_pow_eq_rpow`: `(√t)⁻¹ ^ n = t ^ (-n/2)` for `0 ≤ t`.
* `Real.inv_sqrt_rpow_eq_rpow`: `(√t)⁻¹ ^ x = t ^ (-x/2)` for `0 ≤ t` and real `x`.
* `Real.one_sub_mul_one_sub_sq_rpow_neg_one_div_two`:
  `(1 - x) (1 - x²)^(-1/2) = √(1 - x) / √(1 + x)` for every real `x`.
* `Real.rpow_eventuallyEq_exp_mul_log`: `x ^ q = exp (q * log x)` eventually along a filter on
  which `x` is eventually positive.
* `Real.rpow_add_rpow_neg_eq_two_mul_cosh` and `Real.exp_rpow_add_exp_rpow_neg`:
  `x ^ p + x ^ (-p) = 2 cosh (p log x)` for `0 < x`, and `exp y ^ p + exp y ^ (-p) = 2 cosh (p y)`.
* `Real.sqrt_pow_eq_rpow`: `√(x ^ n) = x ^ (n / 2)` for `0 ≤ x`.
* `Real.pow_sqrt_eq_rpow`: `√x ^ n = x ^ (n / 2)` for `0 ≤ x`.
* `Real.sq_rpow_div_two`: `(x ^ 2) ^ (s / 2) = x ^ s` for `0 ≤ x`.
* `Real.rpow_div_two_sq`: `(x ^ (s / 2)) ^ 2 = x ^ s` for `0 ≤ x`.
* `Real.sqrt_rpow_sq`: `(√x ^ y) ^ 2 = x ^ y` for `0 ≤ x`.
* `Real.rpow_one_div_natCast_sub_le_iff`: `x ^ (1 / (d - i)) ≤ y ↔ x ≤ y ^ (d - i)` for `i < d`
  and nonnegative `x`, `y`.
* `Real.rpow_div_le_rpow_of_rpow_one_div_le`: `X ^ (1 / J) ≤ x → X ^ (s / J) ≤ x ^ s` for
  `0 ≤ X` and `0 ≤ s`.
* `Real.rpow_one_sub_inv_natCast_pow`: `(x ^ (1 - 1/n)) ^ n = x ^ (n - 1)` for `0 ≤ x` and
  `n ≠ 0`.
* `Real.le_div_pow_of_mul_rpow_inv_le`: `n * x ^ (1 / n) ≤ t → x ≤ (t / n) ^ n` for `0 ≤ x`
  and `n ≠ 0`.
* `Real.pow_le_rpow_pow_of_le_mul`: `b ^ n ≤ (b ^ δ) ^ r` when `1 ≤ b` and `n ≤ δ r`.
* `Real.pow_succ_rpow_mul_pow_rpow`: `(a ^ (n + 1)) ^ B * (a ^ n) ^ C = a ^ B * (a ^ (B + C)) ^ n`
  for `0 < a`.
* `Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul`: `b ^ (s x) ≤ b ^ (|s| L) b ^ (s y)` when `1 ≤ b`
  and `|x - y| ≤ L`.
* `Real.rpow_mul_mul_rpow_neg_mul_le_one`: `b ^ (s x) b ^ (-s y) ≤ 1` when `1 ≤ b`, `s ≤ 0` and
  `y ≤ x`.
* `Real.pow_div_pow_pow_eq_rpow_of_le`: `(x ^ a / x ^ b) ^ M = x ^ (-(M |b - a|))` for `0 < x`
  and `a ≤ b`.
* `Real.rpow_mul_natCast_le_of_mem_Ico`, `Real.rpow_mul_natCast_le_of_mem_Ico'`:
  `b ^ (s k) ≤ b ^ (|s| L) b ^ (s j)` and `b ^ (s j) ≤ b ^ (|s| L) b ^ (s k)` when `1 ≤ b` and
  the natural number `k` lies in the window `j - L ≤ k < j + L`.
* `Real.rpow_neg_pow_mul_rpow_mul_natCast_add`: `(b ^ (-s)) ^ d b ^ (s (d + k)) = b ^ (s k)` for
  `0 < b` and natural numbers `d`, `k`.
* `Real.inv_pow_rpow`: `((x ^ n)⁻¹) ^ r = (x ^ (-r)) ^ n` for `0 ≤ x`.
* `Real.le_mul_rpow_neg_pow_of_rpow_mul_le`: `x ≤ K (b ^ (-s)) ^ j` when `b ^ (s j) x ≤ K` and
  `0 < b`.
* `Real.rpow_le_rpow_abs`: `x ^ a ≤ R ^ |a|` for `0 ≤ x`, `x ≤ R` and `x⁻¹ ≤ R`.
* `Real.rpow_le_one_add`: `x ^ y ≤ 1 + x` for `0 ≤ x` and `0 ≤ y ≤ 1`.
* `Real.image_rpow_Ioo_zero_one`: a positive power maps the open unit interval onto itself.
* `Real.tendsto_pow_div_mul_sub_pow_atTop`: `D ^ n / (n ω (D ^ n - ρ ^ n)) → (n ω)⁻¹` as `D → ∞`.
* `Real.le_one_of_forall_pow_le_mul_rpow`: `r ≤ 1` when `r ^ n ≤ C * (1 + n) ^ s` for all `n`.
* `Real.le_of_forall_natCast_rpow_le_mul_rpow`: `b ≤ a` when `n ^ b ≤ C * n ^ a` for all `n`.
* `Real.eq_zero_of_forall_rpow_le`: `e = 0` when `c ^ e ≤ K` for all `c > 0`.
* `Real.eq_zero_of_forall_zpow_rpow_le`: `e = 0` when `(b ^ k) ^ e ≤ K` for all `k ∈ ℤ` and some
  `b > 1`.
* `Real.rpow_sub_le_div_of_ofReal_rpow_mul_le`: `x ^ (a - b) ≤ C B / Φ` in `ℝ` from
  `x ^ a Φ ≤ C (x ^ b B)` in `ℝ≥0∞`, for `x > 0`, `Φ ≠ 0` and `B < ∞`.
* `TauCeti.exp_neg_mul_abs_isLittleO_abs_rpow_cocompact`: a positive-rate exponential beats every
  real power at both ends of the real line.
* `Real.rpow_le_exp_neg_mul`: `A ^ c ≤ e^{-c t}` when `0 ≤ A ≤ e^{-t}` and `0 ≤ c`.
* `Real.rpow_eq_rpow_sub_one_mul`: `t ^ s = t ^ (s - 1) t` for `0 ≤ t` and `s ≠ 0`.
* `Real.rpow_one_sub_eq_inv_rpow_sub_one`: `t ^ (1 - s) = (t ^ (s - 1))⁻¹` for `0 ≤ t`.
* `Real.mul_rpow_of_nonneg_left`: `(a t) ^ z = a ^ z t ^ z` for `0 ≤ a` and every real `t`.
* `Real.mul_rpow_mul_mul_rpow_of_add_eq_one`: `(t x) ^ a (t y) ^ b = t x ^ a y ^ b` for `0 ≤ t`
  and `a + b = 1`, for all real `x`, `y`, `a` and `b`.
* `Real.rpow_rpow_mul_rpow_rpow_of_add_eq`: `(x ^ y) ^ a (x ^ z) ^ b = x ^ w` for `0 ≤ x` and
  `y a + z b = w ≠ 0`.
* `Real.le_rpow_mul_rpow_of_le_of_le`: `P ≤ A` and `P ≤ B` give `P ≤ A ^ δ B ^ (1 - δ)` for
  `0 ≤ P` and `0 ≤ δ ≤ 1`.
* `Real.le_mul_rpow_mul_rpow_of_le_of_le`: `P ≤ K a ^ e` and `P ≤ K a ^ (e - c) r` give
  `P ≤ K a ^ (e - c θ) r ^ θ` for `0 ≤ P`, `0 ≤ K`, `0 < a`, `0 ≤ r` and `0 ≤ θ ≤ 1`.
* `Real.exists_rpow_mul_eq_geomMean_rpow`: for `a, b, θ > 0` and `(1 - θ) r₀ + θ r₁ = 1`, a
  dilation factor `c > 0` turns `a`, `b` into `c ^ θ a = m ^ r₀` and `c ^ (θ - 1) b = m ^ r₁`,
  where `m = a ^ (1 - θ) b ^ θ`.
* `Real.rpow_mul_mul_le_rpow_mul_rpow`: `s ^ p u ≤ M` gives `s ^ (p θ) u ≤ M ^ θ u ^ (1 - θ)` for
  `0 ≤ s`, `0 ≤ u` and `0 ≤ θ`.
* `Real.rpow_le_mul_of_mul_le_of_inv_le`: from `a * b ≤ K` and `t⁻¹ ≤ c * b ^ q`, deduce
  `a ^ q ≤ K ^ q * c * t`.
* `Real.le_mul_rpow_one_div_iff`: `a ≤ C * I ^ (1 / q) ↔ a ^ q ≤ C ^ q * I` for nonnegative
  `a`, `C`, `I` and `0 < q`.
* `Real.exists_le_mul_rpow_lt_of_neg`: for `0 < ε` and `p < 0`, arbitrarily large `R'` satisfy
  `M * R' ^ p < ε`.
* `Real.exists_pos_mul_rpow_lt`: for `0 < ε` and a nonzero exponent `δ`, some `r > 0` satisfies
  `K * r ^ δ < ε`.
* `Real.rpow_sub_mul_mul_rpow_mul`: `x ^ ((s - a) t) x ^ (a t) = x ^ (s t)` for `0 < x`.
* `Real.rpow_sub_pow_mul_rpow_mul_natCast`: `(x ^ (s - a)) ^ n x ^ (a n) = x ^ (s n)` for
  `0 < x`.
* `Real.rpow_sub_mul_rpow_sub`: `x ^ (b - a) x ^ (c - b) = x ^ (c - a)` for `0 < x`.
* `Real.pow_sub_eq_rpow_sub`: `x ^ (n - j) = x ^ ((n : ℝ) - j)` for natural numbers `j ≤ n`.
* `Real.rpow_neg_natCast_add`: `x ^ (-(n + a)) = x⁻¹ ^ n x ^ (-a)` for `0 < x`.
* `Real.rpow_mul_le_rpow_add_one`: `T ^ S * x ≤ R' ^ (S + 1)` for `0 < R' ≤ T`, `x ≤ T` and
  `S + 1 ≤ 0`.
* `Function.HasFiniteSupport.hasFiniteMulSupport_fun_rpow`: real powers with finitely supported
  exponents have finite multiplicative support.
* `Real.rpow_finsum_of_pos`: `a ^ (∑ᶠ i, f i) = ∏ᶠ i, a ^ f i` for `0 < a` and finitely supported
  `f`.
* `Real.finprod_rpow`: `(∏ᶠ i, f i) ^ r = ∏ᶠ i, f i ^ r` for nonnegative `f` with finite
  multiplicative support.
* `Real.le_sqrt_mul_rpow_sub_one_of_sq_le`: `x ≤ √B * d ^ (β - 1)` when
  `d ^ 2 * x ^ 2 ≤ B * d ^ (2 * β)` with `d > 0`, the step turning a mean-value bound on `d ^ 2 *
  x ^ 2` into a pointwise power bound on `x`.
* `Real.exists_pos_le_sqrt_mul_rpow_sub_one_of_le_mul_rpow`: power decay `E r ≤ A * r ^ (2 * β)`
  of an energy, with a small-energy bound `d ^ 2 * x ^ 2 ≤ K * E (2 * d)`, gives
  `x ≤ √B * d ^ (β - 1)` for small `d`.
* `Real.le_rpow_inv_mul_of_rpow_le`: `x ≤ r ^ r⁻¹ n` when `x ^ r ≤ (r - 1) y ^ r + z ^ r` with
  `1 ≤ r` and `0 ≤ y, z ≤ n`, the step turning an `Lʳ` trace inequality into a linear bound.
* `Real.quasiconvexOn_rpow_Ioi`: `u ↦ u ^ t` is quasiconvex on `(0, ∞)`.
* `Real.monotone_max_zero_rpow`, `Real.convexOn_max_zero_rpow`: `t ↦ (max t 0) ^ q` is monotone
  for `0 ≤ q` and convex for `1 ≤ q`.
* `Real.natCast_mul_rpow_sub_one_div_two_le_sum_pow`:
  `q * x ^ ((q - 1) / 2) ≤ ∑ j : Fin q, x ^ (j : ℕ)` for `0 ≤ x`.
* `Finsupp.prod_pow_rpow`: `(μ.prod (c · ^ ·)) ^ a = μ.prod fun i k ↦ (c i ^ a) ^ k` for `c`
  nonnegative on `μ.support`.
* `TauCeti.continuousOn_rpow_mul_comp_add`: continuity on `(0, ∞)` of
  `t ↦ t ^ q * g (c * t ^ p + φ)` for any continuous `g : ℝ → ℝ`.
* `TauCeti.abs_min_norm_rpow_one_le_one`: the truncated cusp `x ↦ min (‖x‖ ^ a) 1` is bounded
  by `1`.
* `TauCeti.max_norm_rpow_pos`: for `x ≠ 0` the truncated power `max ‖x‖ ‖y‖ ^ p` is positive.
* `TauCeti.continuous_max_norm_rpow`: for `x ≠ 0` the map `y ↦ max ‖x‖ ‖y‖ ^ p` is continuous.
* `TauCeti.isGLB_mul_rpow_of_ne_zero`: a single nonzero power `P c ^ a` with `P ≥ 0` has
  infimum `0` on `(0, ∞)`.
* `TauCeti.isGLB_mul_rpow_of_mul_le`: for `u < 0`, the infimum of `a c ^ u` over the scales
  `c > 0` with `B c ≤ e` is `a (B / e) ^ (-u)`, also when `B = 0`.
-/

public section

open Filter Topology Asymptotics

namespace Real

/-- For a nonnegative real number `a`, taking the real power `s / 2` of `a ^ 2` gives `a ^ s`. -/
@[simp]
theorem sq_rpow_div_two {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : (a ^ 2) ^ (s / 2) = a ^ s := by
  rw [rpow_div_two_eq_sqrt s (sq_nonneg a), sqrt_sq ha]

end Real

/-! ### Two-sided exponential decay -/

namespace TauCeti

end TauCeti
