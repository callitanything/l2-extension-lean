module

public import KahlerExtension.Cutoffs.Distance.Profile
public import KahlerExtension.Foundations.Weak.Holomorphic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Global Lipschitz control for compactly supported functions

The last topological step for the distance cutoffs for Lemma 3.1(b)
of the manuscript, also used with compactly supported test functions.
-/

public section

open Set Metric
open scoped NNReal

namespace KahlerExtension

variable {E : Type*} [MetricSpace E] [ProperSpace E]

/-- On a proper metric space, if ρ is locally Lipschitz on the open set D and its sublevel ρ ≤ R
in D is compact, the distance cutoff, extended by zero, is globally Lipschitz. -/
theorem cutoff_lipschitz {D : Set E} {ρ : E → ℝ} {R : ℝ}
    (hD : IsOpen D) (hρ : LocallyLipschitzOn D ρ) (hR : 0 < R)
    (hc : IsCompact (D ∩ {z | ρ z ≤ R})) :
    ∃ K : ℝ≥0, LipschitzWith K (cutoff D ρ R) := by
  apply lipschitzWith_of_compact_support (f := cutoff D ρ R)
  · exact cutoff_locallyLipschitz hD hρ hR hc
  · exact cutoff_hasCompactSupport hR hc

end KahlerExtension
