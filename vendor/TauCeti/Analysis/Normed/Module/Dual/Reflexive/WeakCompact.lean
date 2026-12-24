/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Module/Dual/Reflexive/WeakCompact.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.Sequences
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.Dual.Goldstine
import TauCeti.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Reflexivity and weak compactness

A real or complex seminormed space is reflexive if and only if its closed unit ball is
weakly compact. More generally, every norm-closed bounded real-convex set in a reflexive space is
weakly compact. This rests on `TauCeti.isCompact_closure_toWeakSpace_of_isBounded` from
`TauCeti.Analysis.Normed.Module.DoubleDual`: over any proper nontrivially normed field, every
bounded set in a reflexive space has weakly compact closure.

Reflexivity means surjectivity of `NormedSpace.inclusionInDoubleDual`. No completeness,
separability or separation hypothesis is needed for the equivalence. Either condition also implies
completeness (`TauCeti.completeSpace_of_surjective_inclusionInDoubleDual`). The topology changes
are explicit, using `toWeakSpace` and `NormedSpace.inclusionInDoubleDualWeak`.

The forward direction transports Banach–Alaoglu along the inducing bidual map;
the reverse direction uses Goldstine's theorem.

With Šmulian's theorem (`TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure`), every bounded
sequence in a reflexive real or complex normed space has a weakly convergent subsequence
(`TauCeti.tendsto_subseq_toWeakSpace_of_isBounded`), and every norm-bounded, sequentially weakly
closed subset is weakly compact (`TauCeti.isCompact_toWeakSpace_of_isBounded_of_isSeqClosed`).
Consequently a bounded operator from a reflexive seminormed space into a normed space maps closed
balls to norm-closed sets (`ContinuousLinearMap.isClosed_image_closedBall`).

## References

* R. E. Megginson, *An Introduction to Banach Space Theory*, §2.6.
-/

public section

open Bornology Filter Function Metric Set Topology
open NormedSpace

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Norm-closed bounded real-convex subsets of a reflexive seminormed space are weakly compact.
Convexity over real scalars also covers complex seminormed spaces. -/
theorem isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
    (hE : Surjective (inclusionInDoubleDual 𝕜 E))
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {s : Set E}
    (hclosed : IsClosed s) (hconv : Convex ℝ s) (hbound : IsBounded s) :
    IsCompact (toWeakSpace 𝕜 E '' s) := by
  have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace' 𝕜
  rw [← hclosed.closure_eq, hconv.toWeakSpace_closure 𝕜]
  exact isCompact_closure_toWeakSpace_of_isBounded hE hbound

/-- Every closed ball in a reflexive seminormed space is weakly compact, including balls
of zero or negative radius. -/
theorem isCompact_toWeakSpace_closedBall
    (hE : Surjective (inclusionInDoubleDual 𝕜 E)) (x : E) (r : ℝ) :
    IsCompact (toWeakSpace 𝕜 E '' closedBall x r) := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := .of_algebraMap_smul fun _ _ ↦ rfl
  exact isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hE
    isClosed_closedBall (convex_closedBall x r) isBounded_closedBall

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

end Normed

end TauCeti
