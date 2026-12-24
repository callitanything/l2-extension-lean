module

public import KahlerExtension.Foundations.MongeAmpere.SmoothCapacity

/-!
# Compact error and open comparison set

The smooth comparison for Proposition 4.1 needs one compact away
from the obstacle and an open neighborhood of the tested compact.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {S : Set E} {s : ℝ} {u : E → ℝ} {p : E} {q β : E → ℝ} {t : ℝ} {A : Set E}

/-- If q ≤ 2t or β ≥ 3/4 at each point of A, there is a compact subset L of the closed ball,
disjoint from A, that contains every point of the open ball with q ≥ 5t/2 and β ≤ 1/2. Here
t > 0, β is continuous and q is continuous on the closed ball. -/
theorem exists_compact_error (ht : 0 < t) (hβ : Continuous β)
    (hq : ContinuousOn q (closedBall p s))
    (hA : ∀ z ∈ A, q z ≤ 2 * t ∨ 3 / 4 ≤ β z) :
    ∃ L : Set E, IsCompact L ∧ L ⊆ closedBall p s \ A ∧
      ∀ z ∈ ball p s, 5 * t / 2 ≤ q z → β z ≤ 1 / 2 → z ∈ L := by
  let L : Set E := (closedBall p s ∩ q ⁻¹' Ici (5 * t / 2)) ∩ β ⁻¹' Iic (1 / 2)
  have hclosed : IsClosed L :=
    (hq.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici).inter
      (isClosed_Iic.preimage hβ)
  refine ⟨L, (isCompact_closedBall p s).of_isClosed_subset hclosed (fun z hz => hz.1.1), ?_, ?_⟩
  · intro z hz
    refine ⟨hz.1.1, ?_⟩
    intro hzA
    rcases hA z hzA with hqz | hβz
    · have := hz.1.2
      change 5 * t / 2 ≤ q z at this
      linarith
    · have := hz.2
      change β z ≤ 1 / 2 at this
      linarith
  · intro z hz hqz hβz
    exact ⟨⟨ball_subset_closedBall hz, hqz⟩, hβz⟩

omit [FiniteDimensional ℂ E] in
omit [InnerProductSpace ℂ E] in
/-- If q ≥ 4t on a subset S of the open ball that avoids the closed support of u, then S has an
open neighborhood in the ball on which q > 7t/2 and u = 0. Here t > 0 and q is continuous on the
closed ball. -/
theorem exists_comparison_open (ht : 0 < t) (hS : S ⊆ ball p s)
    (hq : ContinuousOn q (closedBall p s))
    (hH : ∀ z ∈ S, 4 * t ≤ q z ∧ z ∉ tsupport u) :
    ∃ V : Set E, IsOpen V ∧ S ⊆ V ∧ V ⊆ ball p s ∧
      ∀ z ∈ V, 7 * t / 2 < q z ∧ u z = 0 := by
  let V : Set E := ball p s ∩ (tsupport u)ᶜ ∩ {z | 7 * t / 2 < q z}
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hqz : ContinuousAt q z :=
      (hq.mono ball_subset_closedBall).continuousAt (isOpen_ball.mem_nhds hz.1.1)
    exact inter_mem (inter_mem (isOpen_ball.mem_nhds hz.1.1)
      (isOpen_compl_iff.mpr (isClosed_tsupport u) |>.mem_nhds hz.1.2))
      (hqz (Ioi_mem_nhds hz.2))
  refine ⟨V, hV, ?_, fun z hz => hz.1.1, ?_⟩
  · intro z hz
    refine ⟨⟨hS hz, (hH z hz).2⟩, ?_⟩
    change 7 * t / 2 < q z
    linarith [(hH z hz).1]
  · intro z hz
    exact ⟨hz.2, image_eq_zero_of_notMem_tsupport hz.1.2⟩

end KahlerExtension
