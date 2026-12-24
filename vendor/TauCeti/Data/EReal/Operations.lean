/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Data/EReal/Operations.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.EReal.Inv

/-!
# Operations on extended real numbers

This file supplements Mathlib's API for arithmetic operations on `EReal`. The common theme is
subtraction in which one operand is a *real* number: both `a - (r : EReal)` and `(r : EReal) - a`
are defined for every extended real `a`, are never of the form `∞ - ∞`, and behave like real
subtraction in the ways recorded here. The file also records that adding a finite extended
nonnegative real to a real number is real addition, that the positive part `EReal.toENNReal` is
left adjoint to the coercion from `ℝ≥0∞`, so that this coercion commutes with infima, that a
nonnegative real bound on the image of `x : ℝ≥0∞` is the bound `x ≤ ENNReal.ofReal r`, that a
real function bounded above minus an `ℝ≥0∞`-valued function finite somewhere has a real
supremum, how combinations `s a + t b - r` with real weights and subtrahend behave, and that
negation distributes over a nonnegative combination in `ℝ≥0∞` read in `EReal`. The named
inclusion `WithTop.toEReal` embeds real heights with a possible top value into `EReal` without
installing a coercion; it is additive. Finally, the adjunction `a + b ≤ c ↔ b ≤ c - a` is
recorded for arbitrary operands, with `c - a` replaced by `⊤` in the cases `c = ⊤` or `a = ⊥`, a
positive finite multiple of a supremum is bounded termwise and equals the supremum of the multiples,
a nonzero real factor cancels against the same factor of a real denominator, and `x ≤ y` follows
from `x ≤ y + δ` for every positive real `δ`.

## Main results

* `EReal.iInf_sub_coe` — subtracting a real constant commutes with an infimum in `EReal`;
* `EReal.coe_sub_add_coe` — subtracting a sum whose final term is real can be reassociated when
  the minuend is real;
* `EReal.coe_sub_le_comm` — the two subtrahends of a real minuend can be exchanged across an
  inequality, as in `sub_le_comm` for groups;
* `EReal.sub_iInf` — subtracting an infimum gives the supremum of the differences;
* `EReal.neg_sub_coe` and `EReal.neg_coe_sub` — negating a difference with one real operand
  exchanges the operands, with no finiteness hypothesis on the other;
* `EReal.sub_sub_coe_eq_add_coe_sub` and `EReal.sub_coe_add_eq_add_sub` — a real subtrahend
  moves freely through sums and differences, as in `sub_sub_eq_add_sub` and `sub_add_eq_add_sub`
  for groups;
* `EReal.sub_coe_eq_sub_coe_add` and `EReal.coe_ennreal_add_ofReal_sub_add` — changing a real
  subtrahend or summand from `a` to `b` adds `b - a`;
* `EReal.sub_coe_eq_iff_eq_add_coe` — a real subtrahend can be moved across an equation, as in
  `sub_eq_iff_eq_add` for groups;
* `EReal.add_eq_coe_iff_neg_add_neg_eq` — an equation between a sum and a real number can be
  negated term by term;
* `EReal.add_coe_eq_iff_neg_eq_neg_add_coe` — an equation `x + r = y` with a real summand
  holds exactly when `-x = -y + r`;
* `EReal.coe_le_coe_add_coe_ennreal_iff` — an inequality `x ≤ y + I` with `x`, `y` real and `I` a
  finite extended nonnegative real is the corresponding inequality between reals;
* `EReal.coe_add_coe_ennreal_le_coe_add_coe_ennreal_iff` — likewise for an inequality
  `x + I ≤ y + J` with `I`, `J` finite extended nonnegative reals;
* `EReal.toENNReal_le_iff` and `EReal.gc_toENNReal_coe` — an extended real is at most
  `a : ℝ≥0∞` exactly when its positive part `EReal.toENNReal` is at most `a`, so `EReal.toENNReal`
  is left adjoint to the coercion from `ℝ≥0∞`;
* `EReal.coe_ennreal_iInf` — the coercion from `ℝ≥0∞` to `EReal` commutes with infima;
* `TauCeti.EReal.neg_coe_ennreal_biInf_le_iff` — a bound `-(⨅ x ∈ s, f x) ≤ b` holds exactly
  when `-(f x) ≤ b` for every `x ∈ s`, the form of a large deviation lower bound over an open set;
* `TauCeti.EReal.add_neg_coe_ennreal_biInf_le_iff` — for an extended real `c`, a bound
  `c + -(⨅ x ∈ s, f x) ≤ b` holds exactly when `c - f x ≤ b` for every `x ∈ s`;
* `TauCeti.EReal.coe_sub_coe_ennreal_of_ne_top` and
  `TauCeti.EReal.coe_sub_coe_ennreal_le_of_coe_sub_toReal_le` — for a real `a` and a finite
  `x : ℝ≥0∞`, `a - x` is the real number `a - x.toReal`, and a bound on it reduces to a real
  bound;
* `TauCeti.EReal.coe_ennreal_le_coe_iff_le_ofReal` — a nonnegative real bound `(x : EReal) ≤ r` on
  `x : ℝ≥0∞` is the bound `x ≤ ENNReal.ofReal r`;
* `TauCeti.EReal.coe_ennreal_eq_coe_iff` — the `EReal` image of `x : ℝ≥0∞` is a real number `t`
  exactly when `0 ≤ t` and `x = ENNReal.ofReal t`;
* `TauCeti.EReal.le_neg_coe_ennreal_of_forall_ofReal_le` — a bound `a ≤ -d` by an extended
  nonnegative real `d` follows from the bounds `a ≤ -s` at the real thresholds `s` with
  `ofReal s ≤ d`;
* `TauCeti.EReal.exists_iSup_coe_sub_coe_ennreal_eq_coe` — the supremum `⨆ y, f y - g y` of a
  real function `f` bounded above minus an `ℝ≥0∞`-valued function `g` finite somewhere is a real
  number;
* `EReal.coe_mul_add_coe_mul_eq_top` — a combination `s a + t b` with positive real weights is `⊤`
  when neither `a` nor `b` is `⊥` and one of them is `⊤`;
* `EReal.coe_mul_add_coe_mul_eq_top_of_ne_or_ne` — the same conclusion when one of `a` and `b`
  is `⊤` and the indeterminate sum `⊤ + ⊥` is excluded;
* `EReal.coe_mul_add_coe_mul_sub_coe_ne_top` — a combination `s a + t b - r` with nonnegative
  real weights and a real subtrahend is `≠ ⊤` when `a` and `b` are;
* `EReal.coe_mul_add_coe_mul_sub_le_of_le` — such weighted combinations are monotone in their
  endpoint values;
* `EReal.coe_mul_add_coe_mul_sub_add_sub_comm` — two such combinations with the same weights add
  termwise;
* `EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul` — negating a nonnegative combination
  `a x + b y` of extended nonnegative reals gives the same combination of `-x` and `-y`;
* `EReal.coe_mul_coe_mul_add_coe_mul_sub` — nonnegative real scaling distributes through a
  weighted sum with a real subtrahend;
* `EReal.ne_top_of_coe_mul_ne_top` — a positive real multiple can be `≠ ⊤` only if its operand is;
* `EReal.coe_add_add_eq_of_add_add_eq` — an equation `A + a + b = B + a' + b'` with
  `A B : ℝ≥0∞` and real `a`, `b`, `a'`, `b'` follows from an equation `A + px + py = B + nx + ny`
  in `ℝ≥0∞` and an equation of real differences, provided `px`, `nx`, `py`, `ny` are finite;
  `A` and `B` may be infinite;
* `EReal.coe_mul_le_coe_mul_iff` — multiplication by a positive real preserves and reflects `≤`;
* `EReal.coe_inv_mul_cancel_left` — a nonzero real factor cancels against its inverse;
* `EReal.coe_mul_le_iff_le_coe_inv_mul` and `EReal.le_coe_mul_iff_coe_inv_mul_le` — a positive
  real factor moves across `≤` as its inverse, from either side;
* `EReal.add_le_iff_le_ite` — `a + b ≤ c` is equivalent to `b ≤ c - a` with no finiteness
  hypothesis, once `c - a` is replaced by `⊤` when `c = ⊤` or `a = ⊥`;
* `EReal.mul_iSup_le` — a positive finite multiple of a supremum is bounded termwise;
* `EReal.mul_iSup` — multiplication by a positive finite extended real commutes with suprema;
* `EReal.mul_div_coe_mul_cancel` — `c * (x / (c * t)) = x / t` for real `c ≠ 0` and `t`;
* `EReal.le_of_forall_pos_le_add` — a bound `x ≤ y + δ` for every positive real `δ` gives
  `x ≤ y`;
* `WithTop.toEReal_add` and `WithTop.toEReal_add_sub_coe_add` — the inclusion of `WithTop ℝ` into
  `EReal` is additive, and subtracting a real sum from the image of a sum splits termwise.
-/

public section

open scoped ENNReal

namespace WithTop

end WithTop

namespace EReal

/-- With a real minuend, the subtrahend and the right-hand side of an inequality can be
exchanged: `r - a ≤ b ↔ r - b ≤ a`. This is `sub_le_comm` for `EReal`, and it holds with no
finiteness hypothesis on `a` or `b`. -/
theorem coe_sub_le_comm {r : ℝ} {a b : EReal} :
    (r : EReal) - a ≤ b ↔ (r : EReal) - b ≤ a := by
  induction a <;> induction b <;> simp [← coe_sub, add_comm]

/-- Multiplication by a positive real number `c` preserves and reflects the order of `EReal`. -/
@[simp]
theorem coe_mul_le_coe_mul_iff {c : ℝ} (hc : 0 < c) (a b : EReal) :
    (c : EReal) * a ≤ (c : EReal) * b ↔ a ≤ b := by
  have hc' : 0 < (c : EReal) := EReal.coe_pos.2 hc
  rw [← div_le_iff_le_mul hc' (coe_ne_top c), ← mul_div,
    mul_div_cancel (coe_ne_bot c) (coe_ne_top c) hc'.ne']

end EReal

namespace TauCeti.EReal

end TauCeti.EReal

end
