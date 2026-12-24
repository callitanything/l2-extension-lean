/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Module/WeakSpace/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Data.Finset.Update

/-!
# Convergence in the weak topology

A family converges in `WeakSpace 𝕜 E` exactly when its values under every continuous linear
functional converge (`TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto`); over `RCLike`
scalars the real parts of these values suffice
(`TauCeti.tendsto_toWeakSpace_iff_forall_re_eval_tendsto`). This lets
weak convergence be used without unfolding the definition of `WeakSpace` as a `WeakBilin` space;
for instance, continuous linear maps preserve weak convergence
(`ContinuousLinearMap.tendsto_toWeakSpace_comp`).
No injectivity of the duality pairing is needed, since the weak topology is induced by the
evaluations. Sequential closedness of an image `toWeakSpace 𝕜 E '' s` likewise translates directly
to closure of `s` under limits of weakly convergent sequences
(`TauCeti.isSeqClosed_toWeakSpace_image_iff`), and a weakly Cauchy sequence converges weakly as
soon as one of its subsequences does
(`TauCeti.tendsto_toWeakSpace_of_forall_cauchySeq_of_tendsto_subseq`).

Weak convergence in an indexed product is equivalent to coordinatewise weak convergence
(`TauCeti.tendsto_toWeakSpace_pi_apply` and `TauCeti.tendsto_toWeakSpace_pi_iff`).

When the weak topology is Hausdorff, weak convergence implies convergence in the original topology
for families that eventually stay in a compact set
(`TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact`): on a compact set the two topologies agree.

In an infinite-dimensional space every weak neighbourhood of `0` contains a line through a nonzero
vector (`TauCeti.exists_ne_zero_forall_toWeakSpace_smul_mem_of_mem_nhds_zero`): it contains the
common kernel of finitely many continuous linear functionals, which is nonzero.
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- A family converges weakly exactly when its values under every continuous linear functional
converge. -/
theorem tendsto_toWeakSpace_iff_forall_eval_tendsto {α : Type*} {l : Filter α} {u : α → E}
    {x : E} :
    Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) l (𝓝 (toWeakSpace 𝕜 E x)) ↔
      ∀ f : StrongDual 𝕜 E, Tendsto (fun n ↦ f (u n)) l (𝓝 (f x)) :=
  (IsInducing.induced _).tendsto_nhds_iff.trans tendsto_pi_nhds

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

end RCLike

section Uniform

variable {𝕜 E : Type*} [CommSemiring 𝕜] [UniformSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

end Uniform

section Field

variable {𝕜 E : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

end Field

end TauCeti
