/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Data/ENNReal/Inv.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Division estimates in `ℝ≥0∞`

For `a ≤ b` in `ℝ≥0∞` the difference `1 - a / b` lies in `[0, 1]`, and it is read in `ℝ` as
`1 - a.toReal / b.toReal`; when `a < b` it is positive. With `a = n` the dimension and `b = p` an
integrability exponent, this is the Hölder exponent `1 - n / p` of Morrey's embedding, which is `1`
for `p = ∞`.

The file also records exhaustion of an extended nonnegative function by its positive level sets,
and the absorption step of elliptic estimates: a finite quantity bounded by `b` plus half of itself
is at most `2 b`. Finally, an upper bound `x ≤ y` may be checked against the finite values above
`y`, dually to Mathlib's `ENNReal.le_of_forall_nnreal_lt`.

## Main declarations

* `ENNReal.toReal_one_sub_div`: `(1 - a / b).toReal = 1 - a.toReal / b.toReal` for `a ≤ b`.
* `ENNReal.toReal_one_sub_descFactorial_div_pow`:
  `(1 - n.descFactorial m / n ^ m).toReal = 1 - (n.descFactorial m : ℝ) / n ^ m` for any `n m : ℕ`.
* `ENNReal.one_sub_one_div_toReal_nonneg`: for `1 ≤ p`, the Hölder exponent `1 - 1 / p.toReal`
  is nonnegative.
* `ENNReal.one_le_toReal_sub_one`: a finite exponent `2 ≤ r` has `1 ≤ r.toReal - 1`.
* `ENNReal.one_le_coe_of_two_le`: an exponent `2 ≤ q` in `ℝ≥0` satisfies `1 ≤ q` in `ℝ≥0∞`.
* `ENNReal.one_div_toReal_sub_one_div_toReal_nonneg`: for `0 < p ≤ q`, the exponent
  `1 / p.toReal - 1 / q.toReal` is nonnegative.
* `ENNReal.one_div_toReal_inj`: on nonzero exponents, `s ↦ 1 / s.toReal` is injective.
* `ENNReal.two_le_of_toReal_inv_le`: an exponent `r ≠ 0` with `1 / r ≤ 1 / 2` satisfies `2 ≤ r`;
  conversely `ENNReal.toReal_inv_le_of_two_le`: an exponent `2 ≤ r` has `1 / r ≤ 1 / 2`.
  Together, `ENNReal.image_toReal_inv_Ici_two`: the reciprocals of the exponents `2 ≤ r` fill
  `[0, 1/2]`.
* `ENNReal.toReal_inv_eq_zero_iff`, `ENNReal.toReal_inv_eq_inv_natCast_iff`,
  `ENNReal.toReal_inv_le_inv_natCast_iff`: for `r ≠ 0`, `1 / r = 0` exactly when `r = ∞`, and for
  `n ≠ 0`, `1 / r = 1 / n` exactly when `r = n` and `1 / r ≤ 1 / n` exactly when `n ≤ r`.
* `ENNReal.one_sub_one_div_toReal_nonneg`, `ENNReal.toReal_inv_lt_one`: for `1 ≤ p` (resp.
  `1 < p`), the Hölder exponent `1 - 1 / p.toReal` is nonnegative (resp. `p.toReal⁻¹ < 1`).
* `ENNReal.toReal_inv_lt_toReal_inv`: for `0 < a < b`, the reciprocal exponents satisfy
  `b.toReal⁻¹ < a.toReal⁻¹`.
* `ENNReal.one_div_toReal_sub_one_div_toReal_nonneg`, `ENNReal.toReal_inv_sub_toReal_inv_le_one`,
  `ENNReal.toReal_inv_sub_toReal_inv_lt_one`: bounds in `[0, 1]` and `[0, 1)` on the reciprocal
  exponent gap `p.toReal⁻¹ - q.toReal⁻¹`.
* `ENNReal.inv_lt_inv_add_inv_of_le`: `b⁻¹ < c⁻¹ + a⁻¹` for `0 < a ≤ b` and finite `c`.
* `ENNReal.natCast_div_toReal_mem_Icc`: for `n ≤ p`, the exponent `n / p.toReal`, such as `d / p`
  for the dimension `d`, lies in `[0, 1]`.
* `ENNReal.natCast_lt_natCast_mul_iff`: `(n : ℝ≥0∞) < k * p ↔ (n : ℝ) * p.toReal⁻¹ < k` for
  `p ≠ 0`.
* `ENNReal.toNNReal_one_sub_div_pos`: `0 < (1 - a / b).toNNReal` for `a < b`.
* `ENNReal.coe_toNNReal_one_sub_div`, `ENNReal.one_sub_toReal_div_toReal_pos`: for `a ≤ b`,
  `((1 - a / b).toNNReal : ℝ) = 1 - a.toReal / b.toReal`, which is positive when `a < b`.
* `ENNReal.inv_le_inv_mul_add_and_inv_mul_le_inv`: for `n ≤ (j + 1) p`, the exponent
  `q = (j + 1) p` satisfies `1/p ≤ 1/q + j/n` and `1/q ≤ 1/p`.
* `ENNReal.exists_nnreal_two_le_inv_sub_lt_and_inv_add_le_one`: for `r > 1` and `n > 0` with
  `n (2 - r) < 2 r`, a finite exponent `t ≥ 2` with `1/2 - 1/t < 1/n` and `1/r + 1/t ≤ 1`.
* `ENNReal.exists_inv_lt_inv_add_inv_two_and_inv_add_inv_le_iff`: for `0 < q < 2`, an exponent
  `s` with `q⁻¹ < s⁻¹ + 2⁻¹` and `p⁻¹ + s⁻¹ ≤ q⁻¹` exists exactly when `2 < p`.
* `ENNReal.exists_le_lt_lt_add`: for `a ≤ 1`, `ν < 1`, `b ≠ 0` and `a < b + ν`, some `t` with
  `a ≤ t ≤ 1` and `ν < t < b + ν`.
* `ENNReal.le_mul_two_of_le_add_div_two`: the absorption step `a ≤ b + a / 2 → a ≤ 2 b` for
  finite `a`, as used in elliptic estimates.
* `ENNReal.ofReal_pow_div_natCast_div_mul_ofReal_natCast_mul`: the cancellation
  `ofReal (d ^ n / n) / m * ofReal (n * a) = ofReal (a * d ^ n / m.toReal)` for `m` finite and
  nonzero.
* `ENNReal.inv_four_add_inv_four`: the Hölder exponent identity `1/4 + 1/4 = 1/2`.
* `ENNReal.inv_four_div_natCast`, `ENNReal.inv_eight_div_natCast`: the reciprocals of the
  exponents `4 / d` and `8 / d` are `d / 4` and `(d / 4) / 2`.
* `ENNReal.inv_two_add_four_div_natCast`: the reciprocal of the exponent `2 + 4 / d` is
  `(d / (d + 2)) / 2`.
* `ENNReal.two_add_four_div_natCast_eq`: the exponent `2 + 4 / n` equals `m` when `2 n + 4 = m n`.
* `ENNReal.one_lt_one_add_two_div_natCast`, `ENNReal.one_add_two_div_natCast_ne_top`: the exponent
  `1 + 2 / d` lies in `(1, ∞)` for `d ≠ 0`.
* `TauCeti.fact_one_le_four_ennreal`, `TauCeti.fact_one_le_six_ennreal`: `1 ≤ 4` and `1 ≤ 6`,
  recorded as `Fact`s for use with `Lp` spaces.
* `TauCeti.fact_one_le_two_add_four_div_natCast`, `TauCeti.fact_one_le_one_add_two_div_natCast`:
  `1 ≤ 2 + 4 / d` and `1 ≤ 1 + 2 / d`, recorded as `Fact`s for use with `Lp` spaces.
* `ENNReal.inv_mul_inv_mul_cancel`: the Hölder exponent `(c * (p * c)⁻¹)⁻¹` of `c` factors in
  `L^(p * c)` is `p`, for `c` finite and nonzero.
* `ENNReal.le_of_forall_nnreal_gt`: `x ≤ y` follows from `x ≤ r` for every finite `r > y`, the
  dual of Mathlib's `ENNReal.le_of_forall_nnreal_lt`.
* `ENNReal.exists_pow_lt_le_pow_succ`: a finite `t > 1` lies between consecutive natural powers
  of `N > 1`, the natural-exponent form of Mathlib's `ENNReal.exists_mem_Ioc_zpow`.
-/

public section

open scoped ENNReal NNReal

namespace ENNReal

/-- For `0 < p ≤ q`, the difference `1 / p - 1 / q` of reciprocal exponents is nonnegative (with
`1 / ∞` read as `0`). It is the exponent of the measure factor in the inclusion `L^q ⊆ Lᵖ` on a
finite measure space. -/
theorem one_div_toReal_sub_one_div_toReal_nonneg {p q : ℝ≥0∞} (hp : p ≠ 0) (hpq : p ≤ q) :
    0 ≤ 1 / p.toReal - 1 / q.toReal := by
  simpa only [one_div, toReal_inv, sub_nonneg] using
    toReal_mono (inv_ne_top.2 hp) (ENNReal.inv_le_inv.2 hpq)

end ENNReal

namespace TauCeti

end TauCeti
