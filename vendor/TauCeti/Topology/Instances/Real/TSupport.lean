/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Instances/Real/TSupport.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Support

/-!
# Supports inside an open interval and a strip

A function on `ℝ` whose topological support is contained in `(0, R)` has its support inside
`(0, R')` for some `R' < R`: the support is closed and the interval is a ball in a proper space.

A function on a strip `ℝ × X` vanishing whenever the first coordinate lies outside `(a, b)` has
its topological support in the closed strip `[a, b] × X`, so it vanishes near every point outside
that strip. Conversely, a function with compact support in the image of a half-strip
`(R, ∞) × X`, along which a continuous function grows strictly with the first coordinate, vanishes
on the half-strip beyond some `b`.

A function whose positive closed support `tsupport f ∩ Ioi 0` is compact has that support inside
an interval `[a, b]` with `0 < a`, and the reflection `y ↦ f y⁻¹` again has compact positive
closed support. Such a function vanishes eventually at `∞` and on a right neighbourhood of `0`.

## Main results

* `TauCeti.exists_lt_tsupport_subset_Ioo`: the support shrinks to `(0, R')` with `R' < R`.
* `TauCeti.eventuallyEq_zero_of_forall_notMem_Ioo_of_fst_notMem_Icc`: a function on `ℝ × X`
  vanishing for `s ∉ (a, b)` vanishes near every point whose first coordinate is outside `[a, b]`.
* `HasCompactSupport.exists_forall_notMem_Ioo_comp_eq_zero`: a function with compact support in
  the image `ψ ((R, ∞) × X)` of a map along which a continuous function grows strictly with the
  first coordinate vanishes along `ψ` outside a band `(R, b) × X`.
* `IsCompact.exists_pos_tsupport_inter_Ioi_subset_Icc`: a compact positive closed support lies in
  some `[a, b]` with `0 < a`.
* `IsCompact.eventuallyEq_zero_atTop_of_tsupport_inter_Ioi`,
  `IsCompact.eventuallyEq_zero_nhdsGT_of_tsupport_inter_Ioi`: such a function vanishes
  eventually at `∞` and on a right neighbourhood of `0`.
* `IsCompact.tsupport_comp_inv_inter_Ioi`: reflecting by `y ↦ y⁻¹` preserves compactness
  of the positive closed support.
-/

public section

namespace TauCeti

open Metric Set
open scoped Topology

variable {R : ℝ} {F : Type*} [Zero F]

/-- A test function `ψ` supported in `(0, R)` is supported in some `(0, R')` with `R' < R`. -/
lemma exists_lt_tsupport_subset_Ioo (hR : 0 < R) {ψ : ℝ → F}
    (hψs : tsupport ψ ⊆ Ioo 0 R) : ∃ R', 0 < R' ∧ R' < R ∧ tsupport ψ ⊆ Ioo 0 R' := by
  have hball : Ioo (0 : ℝ) R = ball (R / 2) (R / 2) := by
    rw [Real.ball_eq_Ioo]
    congr 1 <;> ring
  obtain ⟨r, hr, hψr⟩ :=
    exists_pos_lt_subset_ball (half_pos hR) (isClosed_tsupport ψ) (hball ▸ hψs)
  rw [Real.ball_eq_Ioo] at hψr
  exact ⟨R / 2 + r, by linarith [hr.1], by linarith [hr.2],
    hψr.trans (Ioo_subset_Ioo (by linarith [hr.2]) le_rfl)⟩

end TauCeti
