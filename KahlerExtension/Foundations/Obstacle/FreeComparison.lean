module

public import KahlerExtension.Foundations.Obstacle.ObstacleBase
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Comparison outside a compact obstacle

In the approximation argument for Lemma 2.2 the obstacle
has a smaller compact core, with one unit of room in every
constraint outside the original compact.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {F A : Set E}

/-- No global continuous plurisubharmonic test bounded by one on
a small ball may cross the function from below inside that ball. -/
def HasFreeComparison (D : Set E) (u : E → ℝ) : Prop :=
  ∀ x : E, ∀ ρ : ℝ, 0 < ρ → closedBall x ρ ⊆ D →
    ∀ q : E → ℝ, Continuous q → IsPSHOn (fun z => (q z : EReal)) univ →
      (∀ z ∈ ball x ρ, q z ≤ 1) → (∀ z ∈ sphere x ρ, q z < u z) →
      q x ≤ u x

omit [InnerProductSpace ℂ E] in
/-- If a compact set `F` lies in the interior of `A`, then the points outside `A` have distance at
least some `d > 0` from all points of `F`. -/
theorem exists_free_distance (hF : IsCompact F) (hFA : F ⊆ interior A) :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∉ A, ∀ y ∈ F, d ≤ ‖z - y‖ := by
  obtain ⟨d, hd, hs⟩ := hF.exists_thickening_subset_open isOpen_interior hFA
  refine ⟨d, hd, ?_⟩
  intro z hz y hy
  rw [← dist_eq_norm]
  exact le_of_not_gt fun hl => hz (interior_subset (hs (mem_thickening_iff.mpr ⟨y, hy, hl⟩)))

end KahlerExtension
