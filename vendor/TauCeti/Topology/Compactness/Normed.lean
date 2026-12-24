/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Compactness/Normed.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Topology.Compactness.Compact

/-!
# Uniform local properties and norm bounds over compact parameter sets

This file records a uniform local boundedness consequence of continuity over a compact family.
Such bounds provide constant dominating functions for compact-parameter integration.
It also gives a norm-ball version of the tube lemma for properties near a compact fiber.

## Main declarations

* `IsCompact.exists_pos_forall_norm_lt`: a property holding near each point of `{0} × K`
  holds on a uniform norm-ball times `K`.
* `IsCompact.exists_eventually_norm_le`: a function continuous at every point of a compact fiber
  is uniformly bounded on nearby fibers, which remain in any open set containing the original
  fiber.
* `IsCompact.exists_pos_forall_norm_sub_le`: a function continuous at the points of the graph of a
  map over a compact set is uniformly continuous there, in the fibre direction.
* `IsCompact.exists_forall_norm_le_of_eventually_eq_zero`: a function continuous on `K × X`, with
  `K` compact, vanishing outside `K × L` for a compact `L ⊆ X`, is bounded on `K × X`.
* `IsCompact.exists_forall_le_and_one_le_mul_of_continuousOn`: a real function continuous and
  positive on a compact set `K` satisfies `w ≤ Λ` and `1 ≤ Λ w` on `K`, for some `Λ ≥ 0`.
* `IsCompact.continuousAt_of_abs_sub_le_mul`: a real function whose increments at `σ₀` are
  controlled by the supremum over a compact set `K` of a continuous nonnegative function vanishing
  at `σ₀` is continuous at `σ₀`.
* `IsCompact.exists_norm_sum_smul_le`: on a compact set, a finite combination with continuous
  coefficients is bounded by a constant times a common bound of the vectors.
* `TauCeti.exists_nonneg_forall_notMem_norm_lt`: in a compact space covered by open sets `U` and
  `V`, the coordinates of the points of `U` outside `V` are bounded.
* `TauCeti.exists_pos_forall_norm_le_and_exists_norm_eq`: a continuous injective map from a compact
  space with two distinct points into a normed group attains a positive maximal norm.
* `TauCeti.exists_isCompact_subset_mapsTo_affine`: small affine variations of a compact interval
  path fit in one compact subset of its open spatial domain.
* `TauCeti.eventually_principal_closedBall_prod_cocompact_iff`: a statement holds eventually
  along `𝓟 (closedBall 0 s) ×ˢ cocompact E` exactly when it holds on a region `‖p‖ ≤ s`,
  `‖z‖ ≥ R`.
* `TauCeti.not_exists_isCompact_forall_mapsTo_of_tendsto_norm_atTop`: a family whose values at
  one point of `S` have norms tending to infinity has images of `S` in no fixed compact set.
* `TauCeti.tendsto_comap_fst_cocompact_of_eq_zero`: a map on `ℝ × X` vanishing for `|s| > R`
  tends to zero as `|s| → ∞`, uniformly in the second coordinate.
* `TauCeti.tendsto_abs_cocompact_atTop`: `|x|` tends to infinity along `cocompact ℝ`.
-/

public section

open Filter Set
open scoped NNReal Topology

variable {X P H : Type*} [TopologicalSpace X] [TopologicalSpace P] [SeminormedAddGroup H]

/-- A function continuous at every point of `{x₀} × K`, with `K` compact, is uniformly bounded
on `{x} × K` for `x` near `x₀`. These nearby fibers also lie in any open set `W` containing
the original fiber. -/
theorem IsCompact.exists_eventually_norm_le {K : Set P} (hK : IsCompact K)
    {W : Set (X × P)} {F : X × P → H} {x₀ : X} (hW : IsOpen W)
    (hF : ∀ y ∈ K, ContinuousAt F (x₀, y)) (hx₀ : ∀ y ∈ K, (x₀, y) ∈ W) :
    ∃ C, ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, (x, y) ∈ W ∧ ‖F (x, y)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn fun y hy ↦
    ((hF y hy).comp (Continuous.prodMk_right x₀).continuousAt).continuousWithinAt
  refine ⟨C + 1, hK.eventually_forall_of_forall_eventually fun y hy ↦ ?_⟩
  filter_upwards [hW.eventually_mem (hx₀ y hy),
    (hF y hy).norm.eventually_lt_const ((hC y hy).trans_lt (lt_add_one C))] with z hzW hz
  exact ⟨hzW, hz.le⟩

namespace TauCeti

end TauCeti
