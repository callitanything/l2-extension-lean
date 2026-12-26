module

public import OTConverse.Separation.Iteration.Stages
public import OTConverse.Separation.Iteration.FiniteBump

/-!
# Nested neighborhoods in the iteration

The closed neighborhoods form a decreasing sequence. Away from any one of them, later bumps
vanish. This is the geometric input for the local stationarity of the compensated sums.
-/

public section

noncomputable section

open Set Metric Filter Topology Finset
open scoped Classical

namespace OTConverse

/-- The next stage neighborhood lies in the previous stage neighborhood. -/
theorem CoverStage.step_neighborhood_subset {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : Set E} {m : ℕ} {δ : ℕ → ℕ → ℝ} {j : ℕ} {κ : ℝ}
    (hX : ∀ x ∈ X, ‖x‖ ≤ 1)
    {s : CoverStage E X m δ j} {t : CoverStage E X m δ (j + 1)} (h : s.Step κ t) :
    t.closedNeighborhood ⊆ s.closedNeighborhood := by
  have hc : t.cluster ⊆ cthickening t.scale s.cluster :=
    scaledCluster_neighborhood t.centers t.scale_pos.le hX h.2.2.1
  have hr : t.radius + t.scale ≤ s.radius := by
    have hscale := h.2.1
    have hrad := t.radius_le
    have hp := s.radius_pos
    linarith
  exact (cthickening_subset_of_subset t.radius hc).trans
    ((cthickening_cthickening_subset t.radius_pos.le t.scale_pos.le s.cluster).trans
      (cthickening_mono hr s.cluster))

/-- A chain of stage neighborhoods is antitone. -/
theorem stage_neighborhood_antitone {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : Set E} {m : ℕ} {δ : ℕ → ℕ → ℝ} {κ : ℝ}
    (hX : ∀ x ∈ X, ‖x‖ ≤ 1) (stages : ∀ j, CoverStage E X m δ j)
    (hstep : ∀ j, (stages j).Step κ (stages (j + 1))) :
    Antitone (fun j => (stages j).closedNeighborhood) := by
  apply antitone_nat_of_succ_le
  intro j
  exact CoverStage.step_neighborhood_subset hX (hstep j)

/-- The defect radius at one stage is strictly positive. -/
theorem stage_defect_pos {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : Set E} {m : ℕ} {δ : ℕ → ℕ → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (stages : ∀ j, CoverStage E X m δ j) (j : ℕ) :
    0 < κ * (stages (j + 1)).scale / 4 := by
  have h := (stages (j + 1)).scale_pos
  positivity

/-- Each defect neighborhood is contained in its stage neighborhood. -/
theorem stage_defect_subset {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : Set E} {m : ℕ} {δ : ℕ → ℕ → ℝ} {κ : ℝ}
    (_hκ : 0 < κ) (hκ1 : κ < 1) (stages : ∀ j, CoverStage E X m δ j)
    (hstep : ∀ j, (stages j).Step κ (stages (j + 1))) (j : ℕ) :
    cthickening (κ * (stages (j + 1)).scale / 4) (stages j).cluster ⊆
      (stages j).closedNeighborhood := by
  apply cthickening_mono
  have hscale := (hstep j).2.1
  have hr := (stages j).radius_pos
  have hs := (stages (j + 1)).scale_pos
  nlinarith [mul_nonneg (sub_nonneg.mpr hκ1.le) hs.le]

/-- The next stage's central balls cover the current defect neighborhood. -/
theorem stage_defect_covered {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : Set E} {m : ℕ} {δ : ℕ → ℕ → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (stages : ∀ j, CoverStage E X m δ j)
    (hstep : ∀ j, (stages j).Step κ (stages (j + 1))) (j : ℕ) (x : E)
    (hx : x ∈ cthickening (κ * (stages (j + 1)).scale / 4) (stages j).cluster) :
    ∃ y ∈ (stages (j + 1)).centers, dist x y ≤ κ * (stages (j + 1)).scale := by
  let d := κ * (stages (j + 1)).scale / 4
  have hd : 0 < d := stage_defect_pos hκ stages j
  have hx' : x ∈ thickening (2 * d) (stages j).cluster :=
    (cthickening_subset_thickening' (by linarith : 0 < 2 * d) (by linarith : d < 2 * d) _) hx
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.mp hx'
  obtain ⟨y, hy, hzy⟩ := (hstep j).2.2.2 z hz
  refine ⟨y, hy, ?_⟩
  have ht := dist_triangle x z y
  dsimp [d] at hxz
  have hp : 0 < κ * (stages (j + 1)).scale := mul_pos hκ (stages (j + 1)).scale_pos
  nlinarith

/-- Finite-cluster bump tails vanish off the earlier closed neighborhoods. -/
theorem stage_bumps_tail_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : Set E} {m : ℕ} {δ : ℕ → ℕ → ℝ} {κ : ℝ}
    (hX : ∀ x ∈ X, ‖x‖ ≤ 1) (stages : ∀ j, CoverStage E X m δ j)
    (hstep : ∀ j, (stages j).Step κ (stages (j + 1))) (b : ℕ → E → ℝ)
    (hb : ∀ j z, 3 / 2 ≤ ‖z‖ → b j z = 0) :
    ∀ j x, x ∉ (stages j).closedNeighborhood → ∀ k, j < k →
      clusterBump (stages k).centers (stages k).scale (b k) x = 0 := by
  have hant := stage_neighborhood_antitone hX stages hstep
  intro j x hx k hjk
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hjl : j ≤ l := by omega
  have hx' : x ∉ (stages l).closedNeighborhood := fun hh => hx ((hant hjl) hh)
  apply clusterBump_zero (stages (l + 1)).centers (stages (l + 1)).scale_pos (hb (l + 1)) x
  intro y hy
  have hy' : y ∈ (stages l).cluster := (hstep l).2.2.1 y hy
  have hr : 3 / 2 * (stages (l + 1)).scale ≤ (stages l).radius := by
    have hscale := (hstep l).2.1
    have hpos := (stages l).radius_pos
    linarith
  by_contra hn
  have hd : dist x y ≤ (stages l).radius := (lt_of_not_ge hn).le.trans hr
  exact hx' (mem_cthickening_of_dist_le x y _ _ hy' hd)

/-- The initial singleton cluster at scale one is the original set. -/
theorem stage_initial_cluster {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : Set E} {m : ℕ} {δ : ℕ → ℕ → ℝ}
    (stages : ∀ j, CoverStage E X m δ j) (hc : (stages 0).centers = {0})
    (hs : (stages 0).scale = 1) : (stages 0).cluster = X := by
  ext x
  simp [CoverStage.cluster, hc, hs, scaledCluster]

/-- The first closed neighborhood of a unit-sphere set stays away from the origin and
inside the ball of radius two. -/
theorem stage_initial_annulus {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : Set E} {m : ℕ} {δ : ℕ → ℕ → ℝ}
    (hX : X ⊆ sphere (0 : E) 1) (stages : ∀ j, CoverStage E X m δ j)
    (hc : (stages 0).centers = {0}) (hs : (stages 0).scale = 1) :
    (stages 0).closedNeighborhood ⊆ {x : E | 1 / 2 < ‖x‖ ∧ ‖x‖ < 3 / 2} := by
  have hcluster := stage_initial_cluster stages hc hs
  have hr : (stages 0).radius < 1 / 5 := by
    have h := (stages 0).radius_le
    rw [hs] at h
    linarith
  intro x hx
  have hx' : x ∈ thickening (1 / 5) X := by
    apply (cthickening_subset_thickening' (by norm_num : (0 : ℝ) < 1 / 5) hr X)
    simpa [CoverStage.closedNeighborhood, hcluster] using hx
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx'
  have hyn : ‖y‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hX hy
  have habs := abs_norm_sub_norm_le x y
  rw [hyn] at habs
  rw [dist_eq_norm] at hxy
  have hlo := (abs_le.mp habs).1
  have hhi := (abs_le.mp habs).2
  constructor <;> linarith

end OTConverse
