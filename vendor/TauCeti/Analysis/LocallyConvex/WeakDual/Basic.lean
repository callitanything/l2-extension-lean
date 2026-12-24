/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/LocallyConvex/WeakDual/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Weak-star continuity and the real structure on a weak dual

The canonical map from the strong dual to the weak dual and precomposition on weak duals
are continuous, and polars of any zero-neighbourhood basis cover `WeakDual 𝕜 M`
(`WeakDual.exists_mem_polar_of_hasBasis`). Every weak-star continuous linear functional on
`WeakDual 𝕜 F` is evaluation at a point of `F`.
This is Mathlib's weak representation theorem `LinearMap.IsCompatibleDual.toStrongDual_surjective`
for the canonical pairing `topDualPairing 𝕜 F`, stated directly for the `WeakDual` type synonym, so
that it applies to `WeakDual 𝕜 F` whatever instance path elaborated it. Hahn–Banach separation in a
weak dual produces such functionals, and this lemma turns them into points of the predual.

Over `𝕜 = ℝ` or `ℂ`, the dual `WeakDual 𝕜 F` is also a real vector space. A real multiple `c • f`
is the multiple of `f` by the scalar `(c : 𝕜)`, and acts pointwise as multiplication by `(c : 𝕜)`.
This real structure is compatible with the `𝕜`-structure by the general scalar tower instance
`WeakDual.instIsScalarTower` from `TauCeti.Topology.Algebra.Module.Spaces.WeakDual`, and the
instance `WeakDual.instLocallyConvexSpaceReal` records that the weak-star topology is real locally
convex, as needed for real Hahn–Banach separation and the Krein–Milman theorem.
-/

public section

namespace WeakDual

/-- Every weak-star continuous linear functional on `WeakDual 𝕜 F` is evaluation at a point
of `F`. -/
theorem exists_forall_apply_eq_apply {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (l : StrongDual 𝕜 (WeakDual 𝕜 F)) :
    ∃ x : F, ∀ φ : WeakDual 𝕜 F, l φ = φ x := by
  obtain ⟨x, rfl⟩ := LinearMap.IsCompatibleDual.toStrongDual_surjective (WeakDual.pairing 𝕜 F) l
  -- `LinearMap.IsCompatibleDual.toStrongDual` sends `x` to the functional
  -- `(WeakDual.pairing 𝕜 F).flip x`, that is, `φ ↦ φ x`.
  exact ⟨x, fun φ ↦ rfl⟩

section Polar

open Filter
open scoped Topology

end Polar

section Continuity

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

end Continuity

section RCLike

variable {𝕜 F : Type*} [RCLike 𝕜] [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]

/-- The weak-star topology on `WeakDual 𝕜 F` is real locally convex: it is defined by the
seminorms of the canonical dual pairing. -/
instance instLocallyConvexSpaceReal {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] : LocallyConvexSpace ℝ (WeakDual 𝕜 F) :=
  inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing 𝕜 F)))

end RCLike

end WeakDual
