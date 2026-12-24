module

public import KahlerExtension.Foundations.Pseudoconvex.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# An exhaustion by inverse distance to the complement

For the one-dimensional case of Theorem 1.1 only the metric
properties of the inverse square are needed for compactness.
-/

@[expose] public section

noncomputable section

open Set Topology Metric

namespace KahlerExtension

variable {E : Type*} [MetricSpace E] {D : Set E}

/-- Squared reciprocal distance to the complement, used inside a proper open set. -/
def boundaryBarrier (D : Set E) (x : E) : ℝ := (infDist x Dᶜ ^ 2)⁻¹

/-- For an open set `D` with nonempty complement, the squared reciprocal distance to the
complement is continuous on `D`. -/
theorem continuousOn_boundaryBarrier (hD : IsOpen D) (hne : Dᶜ.Nonempty) :
    ContinuousOn (boundaryBarrier D) D := by
  unfold boundaryBarrier
  apply (continuous_infDist_pt Dᶜ).continuousOn.pow 2 |>.inv₀
  intro x hx
  have hp : 0 < infDist x Dᶜ := (hD.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hx)
  exact ne_of_gt (sq_pos_of_pos hp)

/-- For a bounded open set `D` with nonempty complement in a proper metric space, the sublevel
sets in `D` of the squared reciprocal distance to the complement are compact. -/
theorem compact_sublevel_boundaryBarrier [ProperSpace E] (hD : IsOpen D)
    (hne : Dᶜ.Nonempty) (hb : Bornology.IsBounded D) (c : ℝ) :
    IsCompact {x ∈ D | boundaryBarrier D x ≤ c} := by
  have heq : {x ∈ D | boundaryBarrier D x ≤ c} =
      {x | 1 ≤ c * infDist x Dᶜ ^ 2} := by
    ext x
    constructor
    · rintro ⟨hx, hbound⟩
      have hp : 0 < infDist x Dᶜ := (hD.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hx)
      change (infDist x Dᶜ ^ 2)⁻¹ ≤ c at hbound
      have := (div_le_iff₀ (a := c) (b := (1 : ℝ)) (sq_pos_of_pos hp)).mp (by simpa only [one_div] using hbound)
      exact this
    · intro hx
      have hxD : x ∈ D := by
        by_contra hn
        have hz : infDist x Dᶜ = 0 := infDist_zero_of_mem hn
        norm_num [hz] at hx
      have hp : 0 < infDist x Dᶜ := (hD.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hxD)
      refine ⟨hxD, ?_⟩
      change (infDist x Dᶜ ^ 2)⁻¹ ≤ c
      simpa only [one_div] using (div_le_iff₀ (a := c) (b := (1 : ℝ)) (sq_pos_of_pos hp)).mpr hx
  rw [heq]
  apply isCompact_iff_isClosed_bounded.mpr
  constructor
  · exact isClosed_le continuous_const (continuous_const.mul ((continuous_infDist_pt Dᶜ).pow 2))
  · apply hb.subset
    intro x hx
    by_contra hn
    have hz : infDist x Dᶜ = 0 := infDist_zero_of_mem hn
    norm_num [hz] at hx

end KahlerExtension
