/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/ContMDiffMap/Extension.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Extending local smooth data to global smooth maps

Vector-valued data on a closed subset of a smooth manifold extend globally if they
extend smoothly near every point of that subset. The extension can have topological
support inside any prescribed open neighbourhood. This is the partition-of-unity
step in extending velocities from an embedded submanifold to its ambient manifold.

The construction reduces to Mathlib's `exists_contMDiffMap_forall_mem_convex_of_local`, applied
to singleton constraints on the closed set and zero constraints off an open neighbourhood whose
closure lies in the prescribed one.

The pointwise form needs only one bump function: a function that is smooth on a
neighbourhood of a point has the germ there of a globally smooth map
(`ContMDiffOn.exists_contMDiffMap_eventuallyEq`), with no paracompactness assumption.
A smooth map on an open subset, extended arbitrarily outside it, stays smooth on that subset
(`ContMDiffMap.contMDiffOn_extend`), and therefore agrees near any point of the open subset with
the restriction of a global smooth map
(`ContMDiff.exists_contMDiffMap_eventuallyEq_comp_subtype_val`), or of a globally smooth positive
function when it is positive (`ContMDiff.exists_contMDiffMap_pos_eventuallyEq_comp_subtype_val`).
For manifold-valued maps on an open star-convex subset of a finite-dimensional real space,
`ContMDiffOn.exists_contMDiff_eventuallyEq_of_starConvex` gives a global map agreeing near
any set closed in the ambient real space and contained in the domain.
A closed set inside an open set has a smooth `[0, 1]`-valued cutoff equal to one exactly on the
closed set, with topological support in the open set
(`IsClosed.exists_contMDiff_tsupport_subset_eq_one_iff`).
Multiplying by a cutoff with topological support in an open subset `U` turns a smooth map on `U`,
extended by zero, into a smooth map on the whole manifold (`ContMDiffMap.cutoffExtend`).
Reference: M. Hirsch, *Differential Topology*, Chapter 2, §2, and Chapter 8, §1.
-/

public section

open Set Function Topology
open scoped Manifold ContDiff

namespace ContMDiffMap

variable {𝕜 E E' H H' M M' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H' M'] {n : ℕ∞ω}

/-- Extending a smooth map on an open subset arbitrarily outside that subset gives a map that is
smooth on the subset. -/
theorem contMDiffOn_extend (U : TopologicalSpace.Opens M) (f : C^n⟮I, U; I', M'⟯) (g : M → M') :
    ContMDiffOn I I' n (Function.extend Subtype.val f g) U := fun x hx ↦ by
  refine (contMDiffAt_subtype_iff (x := ⟨x, hx⟩)).mp ?_ |>.contMDiffWithinAt
  rw [show (fun z : U ↦ extend Subtype.val f g z) = f from extend_comp Subtype.val_injective _ _]
  exact f.contMDiff _

end ContMDiffMap

section Cutoff

variable {𝕜 E E' F H H' M P : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

namespace ContMDiffMap

variable {U : TopologicalSpace.Opens M} {σ : M → 𝕜}

end ContMDiffMap

end Cutoff

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ∞}
