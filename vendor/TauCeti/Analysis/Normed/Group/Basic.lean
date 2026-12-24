/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Group/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Basic facts about seminormed groups

In a seminormed additive group, the squared distance between two points is at most twice the sum
of their squared distances to any third point: the triangle inequality through `c`, squared with
`(x + y) ^ 2 ≤ 2 (x ^ 2 + y ^ 2)`; likewise the squared norm of a sum of three vectors is at most
three times the sum of their squared norms. The extended norm satisfies the triangle inequality
`‖u - w‖ₑ ≤ ‖u - v‖ₑ + ‖v - w‖ₑ`, membership in an open ball of extended radius is an
extended-norm bound, and `‖x‖ₑ < ENNReal.ofReal r` exactly when `‖x‖ < r`. For `g > 0`, a radius
`r ≥ 0` is at most `ENNReal.ofReal g / ‖ψ‖ₑ` exactly when `r * ‖ψ‖ ≤ g`. Through the point
`b`, a bound `c ‖a - b‖² ≤ r` with `c > 0` bounds `‖a‖²` by `2 / c * r + 2 ‖b‖²`. The
reciprocal transform `(1 + ‖x - a‖²)⁻¹` of a squared distance is at most `1`. Bounds
`‖b‖² ≤ r² T` and `‖a - b‖² ≤ s² T` give `‖a‖² ≤ (r + s)² T`
(`TauCeti.norm_sq_le_of_norm_sq_le_of_norm_sub_sq_le`).

A bound `α ‖u_h - v‖ ≤ c + K ‖u - v‖` with `α > 0` gives a bound on `‖u - u_h‖`
by the triangle inequality (`TauCeti.norm_sub_le_of_mul_norm_sub_le`).
An inf-sup bound `c ‖x‖ ≤ ‖y‖` with `c > 0` forces `x = 0` when `y = 0`
(`TauCeti.eq_zero_of_mul_norm_le_norm`).

An unbounded set stays unbounded after removing a closed ball, since a closed ball is bounded.

A bound on the norms of a set with two distinct points is positive, since one of the points is
nonzero.

A continuous function on `ℝ` with limits at `±∞` is bounded, and a function continuous on
`[a, ∞)` with a limit at `+∞` is bounded on `[a, ∞)`.

A map bounded by `M` on a set sends it into the closed ball of radius `2 * M` around any of its
values there.

Near `0`, the product `‖x‖ * R` is eventually less than any positive bound. Eventual bounds
`‖g i‖ < r` for every `r > s` pass to `f` along a filter on which `‖f i - g i‖ → 0`.

A sum `z + a` with `‖a‖ < ‖z‖` is nonzero. A point `x = n • y` has `‖x‖ / n ≤ ‖y‖`.

The sum of the squared norms of a nonzero finite family is positive.

The terms of a sequence whose norms decrease strictly are nonzero.

A constant bound on `‖f x‖` over a ball of positive radius is nonnegative, since the ball
contains `0`.

The translation by `c - c₀`, which takes `c₀` to `c`, preserves distances to these centres.

The points at which a map comes within `ε` of a set form the preimage of the union of the closed
`ε`-balls about its points.

A point off a finite set stays farther than `ε` from all of its points for every small enough
`ε > 0`.

Over a pairwise disjoint family of sets `Aᵢ`, a finite sum `∑ᵢ 𝟙_{Aᵢ} cᵢ` is bounded in norm by
any bound on its coefficients (`Pairwise.norm_sum_indicator_le`).

A fixed point `v` of a map `T` with `‖T v‖ ≤ R + γ ‖v‖` and `γ < 1` has norm at most
`R / (1 - γ)`.

A **peak** (`TauCeti.IsPeak`) of a bounded function `F : X → E` is a point `x : X` where `‖F x‖`
strictly exceeds half of `⨆ y, ‖F y‖`, so `‖F y‖ ≤ 2 * ‖F x‖` for all `y`. In particular, any
point whose norm is less than half the norm at some test point cannot be a peak, so regional upper
bounds can rule out peaks there and localize where large values occur. Every bounded function taking
a strictly positive norm has a peak (`TauCeti.exists_isPeak_of_norm_pos`), and in particular every
nonzero bounded function into a normed additive group attains a peak (`TauCeti.exists_isPeak`).

## Main declarations

* `TauCeti.norm_sub_sq_le_two_mul` -- the squared triangle inequality through an intermediate
  point.
* `TauCeti.norm_add_add_sq_le_three_mul` -- the squared triangle inequality for three summands.
* `TauCeti.eNorm_sub_le_eNorm_sub_add_eNorm_sub` -- the triangle inequality for the extended norm.
* `TauCeti.mem_eball_iff_eNorm` -- `b ∈ eball a r ↔ ‖b - a‖ₑ < r`.
* `TauCeti.eNorm_lt_ofReal_iff` -- `‖x‖ₑ < ENNReal.ofReal r ↔ ‖x‖ < r`.
* `TauCeti.coe_le_ofReal_div_enorm_iff` -- `r ≤ ENNReal.ofReal g / ‖ψ‖ₑ ↔ r * ‖ψ‖ ≤ g` for
  `g > 0`.
* `TauCeti.norm_sq_le_of_mul_norm_sub_sq_le` -- `c ‖a - b‖² ≤ r` with `c > 0` bounds `‖a‖²` by
  `2 / c * r + 2 ‖b‖²`.
* `TauCeti.inv_one_add_norm_sub_sq_le_one` -- the reciprocal transform of a squared distance is at
  most `1`.
* `TauCeti.not_isBounded_inter_lt_norm_sub` -- the part of an unbounded set outside a closed ball
  is unbounded.
* `Set.Nontrivial.pos_of_forall_norm_le` -- a bound on the norms of a nontrivial set is positive.
* `TauCeti.exists_forall_norm_le_of_tendsto` -- a continuous function `ℝ → F` with limits at `±∞`
  is bounded.
* `TauCeti.exists_forall_norm_le_of_eventually_eq` -- a continuous function `ℝ → F` that is
  eventually constant at `±∞` is bounded.
* `TauCeti.exists_forall_ge_norm_le_of_tendsto` -- a function `ℝ → F` continuous on `[a, ∞)` with
  a limit at `+∞` is bounded on `[a, ∞)`.
* `TauCeti.exists_enorm_sub_le_mul_of_reflTransGen` -- constants joined by a chain of related
  indices are uniformly close if constants at related indices are.
* `TauCeti.mapsTo_closedBall_of_forall_norm_le` -- a map bounded by `M` on `s` sends `s` into the
  closed ball of radius `2 * M` around any of its values on `s`.
* `TauCeti.eventually_norm_mul_lt` -- eventually near `0`, `‖x‖ * R < ρ` for any `ρ > 0`.
* `Filter.Tendsto.eventually_norm_lt_of_eventually_norm_lt` -- eventual bounds `‖g i‖ < r` for
  all `r > s` pass to `f` when `‖f i - g i‖ → 0`.
* `TauCeti.add_ne_zero_of_norm_lt` -- `z + a ≠ 0` when `‖a‖ < ‖z‖`.
* `TauCeti.norm_div_le_of_nsmul_eq` -- `‖x‖ / n ≤ ‖y‖` when `n • y = x`.
* `TauCeti.sum_norm_sq_pos` -- `0 < ∑ i, ‖v i‖ ^ 2` for a nonzero finite family `v`.
* `TauCeti.ne_zero_of_strictAnti_norm` -- the terms of a family with strictly decreasing norms,
  indexed without a maximum, are nonzero.
* `TauCeti.nonneg_of_forall_norm_lt` -- a constant bound on `‖f x‖` over a ball of positive radius
  is nonnegative.
* `TauCeti.dist_add_sub_eq` -- `dist (x + (c - c₀)) c = dist x c₀`.
* `TauCeti.setOf_exists_norm_sub_le_eq_preimage` -- `{t | ∃ s ∈ S, ‖f t - s‖ ≤ ε}` is the
  preimage under `f` of the union of the closed `ε`-balls about the points of `S`.
* `TauCeti.eventually_not_exists_norm_sub_le` -- a point off a finite set `S` is, for every small
  enough `ε > 0`, farther than `ε` from each point of `S`.
* `TauCeti.norm_le_div_of_isFixedPt` -- a fixed point `v` of `T` with `‖T v‖ ≤ R + γ ‖v‖` and
  `γ < 1` satisfies `‖v‖ ≤ R / (1 - γ)`.
* `TauCeti.IsPeak`, `TauCeti.isPeak_iff`, `TauCeti.IsPeak.norm_le`, `TauCeti.IsPeak.ne_zero`,
  `TauCeti.IsPeak.of_norm_le`, `TauCeti.exists_isPeak_of_norm_pos`, `TauCeti.exists_isPeak` --
  peaks of bounded norm-valued functions, their basic bounds, and their existence.

## Attribution

`TauCeti.IsPeak`, `TauCeti.IsPeak.norm_le`, `TauCeti.IsPeak.ne_zero`, `TauCeti.IsPeak.of_norm_le`,
`TauCeti.exists_isPeak_of_norm_pos`, and `TauCeti.exists_isPeak` are adapted from
`New.Rows.IsPeak`, `New.Rows.IsPeak.norm_le`, `New.Rows.IsPeak.ne_zero`,
`New.Rows.IsPeak.of_norm_le`, and `New.Rows.exists_isPeak` in
`grh/src/Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to `[Norm E]` and
(for `IsPeak.ne_zero` / `exists_isPeak`) to arbitrary `[SeminormedAddGroup E]` /
`[NormedAddGroup E]`.
-/

public section

open Bornology Metric Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- A map bounded by `M` on a set `s` sends `s` into the closed ball of radius `2 * M` around its
value at any point `c ∈ s`. -/
theorem mapsTo_closedBall_of_forall_norm_le {α F : Type*} [SeminormedAddCommGroup F] {f : α → F}
    {s : Set α} {c : α} {M : ℝ} (hM : ∀ y ∈ s, ‖f y‖ ≤ M) (hc : c ∈ s) :
    Set.MapsTo f s (closedBall (f c) (2 * M)) := fun y hy => by
  rw [mem_closedBall]
  linarith [dist_le_norm_add_norm (f y) (f c), hM y hy, hM c hc]

namespace IsPeak

end IsPeak

end TauCeti
