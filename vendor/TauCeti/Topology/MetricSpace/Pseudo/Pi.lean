/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/MetricSpace/Pseudo/Pi.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# The sup distance on finite products

For a product of pseudometric spaces over a one-point index type, the sup distance is the
distance of the only coordinates (`Pi.dist_unique`), so balls, closed balls and spheres are
detected on that coordinate (`Pi.mem_ball_unique`, `Pi.mem_closedBall_unique` and
`Pi.mem_sphere_unique`), and balls and closed balls are preimages under evaluation at that
coordinate (`Pi.ball_unique` and `Pi.closedBall_unique`). This is the pointwise form of
`IsometryEquiv.funUnique`, stated for dependent families.

Over any finite index type, the sup distance controls weighted sums of squared coordinate
distances `∑ᵢ wᵢ dist(xᵢ, pᵢ)²` with nonnegative weights: outside the ball of nonnegative radius
`ρ` around `p` such a sum is at least `c ρ²` for any common lower bound `c` of the weights
(`TauCeti.mul_sq_le_sum_mul_dist_sq_of_notMem_ball`), and on the closed ball of radius `δ` it is
at most `(∑ᵢ wᵢ) δ²` (`TauCeti.sum_mul_dist_sq_le_mul_sq_of_mem_closedBall`). On `ι → ℝ` these
are the weighted sums of squares `∑ᵢ wᵢ (xᵢ - pᵢ)²`, by `Real.dist_eq` and `sq_abs`.

Over a finite index type, the product of the balls of radii `r i` around `c i` is the increasing
union of the concentric product balls of radii `r i - 1 / (k + 1)`
(`TauCeti.exists_polyradius_exhaustion`).
-/

public section

open Metric

variable {ι : Type*} {X : ι → Type*} [Fintype ι] [∀ i, PseudoMetricSpace (X i)]

section Unique

variable [Unique ι]

end Unique

namespace TauCeti

variable {w : ι → ℝ} {x p : ∀ i, X i}

omit [Fintype ι] in
/-- There are polyradii `s k` with `s k i < r i` (namely `s k i = r i - 1 / (k + 1)`) that
increase strictly in `k`, so the concentric product balls of radii `s k i` around `c` form an
increasing family exhausting the product of the balls of radii `r i`. -/
theorem exists_polyradius_exhaustion [Finite ι] (c : ∀ i, X i) (r : ι → ℝ) :
    ∃ s : ℕ → ι → ℝ, (∀ k i, s k i < s (k + 1) i) ∧ Monotone s ∧ (∀ k i, s k i < r i) ∧
      ∀ z ∈ Set.univ.pi fun i ↦ ball (c i) (r i),
        ∃ k, z ∈ Set.univ.pi fun i ↦ ball (c i) (s k i) := by
  refine ⟨fun k i ↦ r i - 1 / ((k : ℝ) + 1), fun k i ↦ ?_, fun m k hmk i ↦ ?_, fun k i ↦ ?_,
    fun z hz ↦ ?_⟩
  · exact sub_lt_sub_left (by exact_mod_cast Nat.one_div_lt_one_div (Nat.lt_succ_self k)) _
  · exact sub_le_sub_left (Nat.one_div_le_one_div hmk) _
  · exact sub_lt_self _ Nat.one_div_pos_of_nat
  · have h (i : ι) : ∀ᶠ k : ℕ in Filter.atTop, dist (z i) (c i) < r i - 1 / ((k : ℝ) + 1) := by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (hz i (Set.mem_univ i)))
      exact Filter.eventually_atTop.2 ⟨n, fun k hk ↦
        lt_sub_comm.1 ((Nat.one_div_le_one_div hk).trans_lt hn)⟩
    obtain ⟨k, hk⟩ := (Filter.eventually_all.2 h).exists
    exact ⟨k, fun i _ ↦ hk i⟩

end TauCeti
