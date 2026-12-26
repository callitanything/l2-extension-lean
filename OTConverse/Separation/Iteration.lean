module

public import OTConverse.Separation.Iteration.StageGeometry
public import OTConverse.Separation.Iteration.CompensatedLimit
public import OTConverse.Separation.LineCover
public import KahlerExtension.Foundations.Plurisubharmonic.LeviPSH

/-!
# Iteration of one-scale bumps

For Theorem 1.5 we need a smooth plurisubharmonic function positive at the
origin and zero on an outer sphere, with sufficiently small line covers
of the exceptional set. The radii for the covers are prescribed in advance
as a function of the stage and the number of discs.
-/

public section

noncomputable section

open Metric Set Filter Topology KahlerExtension
open scoped ContDiff

namespace OTConverse

/-- A form of the construction in Proposition 7.3 with arbitrary prescribed
cover radii, given the uniform neighborhood lemma. -/
theorem exists_singular_bump_of_covers {n : ℕ} (hn : 2 ≤ n)
    (δ : ℕ → ℕ → ℝ) (hδ : ∀ j m, 0 < δ j m) :
    let E := EuclideanSpace ℂ (Fin n)
    (∀ {X : Set E} {m : ℕ}, IsCompact X → HasFiniteSections X m →
      ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ η → HasLineCovers (cthickening t X) m r) →
    ∃ (A : Set E) (u : E → ℝ), IsCompact A ∧ A ⊆ ball 0 2 ∧ (0 : E) ∉ A ∧
      (∀ j : ℕ, ∃ m : ℕ, 0 < m ∧ HasLineCovers A m (δ j m)) ∧
      ContDiffOn ℝ ∞ u Aᶜ ∧ IsPSHOn (fun x => (u x : EReal)) Aᶜ ∧
      1 ≤ u 0 ∧ ∀ z : E, 2 ≤ ‖z‖ → u z = 0 := by
  classical
  dsimp only
  intro hcover
  let E := EuclideanSpace ℂ (Fin n)
  obtain ⟨κ, X, m, hκ, hκ1, hX, hXsphere, hm, hsections, hbump⟩ := exists_oneScale hn
  have hsec : HasFiniteSections X m := hsections
  have hXnorm : ∀ x ∈ X, ‖x‖ ≤ 1 := by
    intro x hx
    have hh := hXsphere hx
    have he : ‖x‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hh
    exact he.le
  obtain ⟨stages, hst0, hsc0, hstep⟩ := exists_stage_chain hX hsec hδ hcover hκ
  let F : ℕ → Set E := fun j => (stages j).closedNeighborhood
  let T : ℕ → Set E := fun j =>
    cthickening (κ * (stages (j + 1)).scale / 4) (stages j).cluster
  let A : Set E := ⋂ j, F j
  let width : ℕ → ℝ := fun j => (κ * (stages (j + 1)).scale / 4) / (stages j).scale
  have hwidth (j : ℕ) : 0 < width j := by
    dsimp [width]
    exact div_pos (stage_defect_pos hκ stages j) (stages j).scale_pos
  have hwidtheq (j : ℕ) : (stages j).scale * width j = κ * (stages (j + 1)).scale / 4 := by
    dsimp [width]
    have hs : (stages j).scale ≠ 0 := ne_of_gt (stages j).scale_pos
    field_simp
  have hex (j : ℕ) := hbump (width j) (hwidth j)
  let b : ℕ → E → ℝ := fun j => Classical.choose (hex j)
  have hb (j : ℕ) := Classical.choose_spec (hex j)
  let g : ℕ → E → ℝ := fun j => clusterBump (stages j).centers (stages j).scale (b j)
  have hg (j : ℕ) : ContDiff ℝ ∞ (g j) := by
    exact (clusterBump_smooth_nonneg (stages j).centers (stages j).scale (hb j).1 (hb j).2.1).1
  have hgc (j : ℕ) : HasCompactSupport (g j) := by
    exact clusterBump_compact (stages j).centers (stages j).scale_pos (hb j).2.2.2.1
  have hFclosed (j : ℕ) : IsClosed (F j) := isClosed_cthickening
  have hTF (j : ℕ) : T j ⊆ F j := stage_defect_subset hκ hκ1 stages hstep j
  have htail : ∀ j x, x ∉ F j → ∀ k, j < k → g k x = 0 :=
    stage_bumps_tail_zero hXnorm stages hstep b (fun j => (hb j).2.2.2.1)
  have haway : ∀ j x, x ∉ T j → ∀ v, 0 ≤ leviValue (g j) x v := by
    intro j x hx v
    apply clusterBump_away (stages j).centers (stages j).scale_pos
      ((hb j).1.of_le (by simp)) (hb j).2.2.2.2.2 x v
    change x ∉ cthickening (κ * (stages (j + 1)).scale / 4)
      (scaledCluster (stages j).centers (stages j).scale X) at hx
    rw [hwidtheq j]
    exact hx
  have hcentral : ∀ j x, x ∈ T j → x ∉ T (j + 1) →
      ∀ v, ‖v‖ ^ 2 ≤ leviValue (g (j + 1)) x v := by
    intro j x hx hxnext v
    obtain ⟨y, hy, hxy⟩ := stage_defect_covered hκ stages hstep j x hx
    apply clusterBump_central (stages (j + 1)).centers (stages (j + 1)).scale_pos
      (hb (j + 1)).1 (hb (j + 1)).2.2.2.2.2 (hb (j + 1)).2.2.2.2.1 x v ?_ y hy hxy
    change x ∉ cthickening (κ * (stages (j + 1 + 1)).scale / 4)
      (scaledCluster (stages (j + 1)).centers (stages (j + 1)).scale X) at hxnext
    rw [hwidtheq (j + 1)]
    exact hxnext
  have hreg := compensatedLimit_regular g F T hFclosed hTF hg hgc htail haway hcentral
  have hF0compact : IsCompact (F 0) := by
    let : ProperSpace E := FiniteDimensional.proper ℂ E
    exact (scaledCluster_compact (stages 0).centers (stages 0).scale hX).cthickening
  have hAclosed : IsClosed A := isClosed_iInter hFclosed
  have hAF (j : ℕ) : A ⊆ F j := iInter_subset F j
  have hAcompact : IsCompact A := hF0compact.of_isClosed_subset hAclosed (hAF 0)
  have hF0ann := stage_initial_annulus hXsphere stages hst0 hsc0
  have hAin : A ⊆ ball (0 : E) 2 := by
    intro x hx
    have hn := hF0ann (hAF 0 hx)
    simpa [mem_ball, dist_zero_right] using (show ‖x‖ < 2 by linarith [hn.2])
  have h0F : (0 : E) ∉ F 0 := by
    intro h
    have hn := (hF0ann h).1
    norm_num at hn
  have h0A : (0 : E) ∉ A := fun h => h0F (hAF 0 h)
  have hcoverA : ∀ j : ℕ, ∃ k : ℕ, 0 < k ∧ HasLineCovers A k (δ j k) := by
    intro j
    refine ⟨(stages j).count, by simp [CoverStage.count], ?_⟩
    exact HasLineCovers.mono (r := δ j (stages j).count) (stages j).covers (hAF j)
  let u : E → ℝ := compensatedLimit g
  have hinit (x : E) : g 0 x = b 0 x := by
    simp [g, clusterBump, hst0, hsc0, scaledBump]
  have hu0 : 1 ≤ u 0 := by
    have he := compensatedLimit_eq g F htail 0 0 h0F
    change u 0 = compensatedPartial g 0 0 at he
    rw [he]
    change 1 ≤ g 0 0
    rw [hinit]
    exact (hb 0).2.2.1
  have huouter (x : E) (hx : 2 ≤ ‖x‖) : u x = 0 := by
    have hxF : x ∉ F 0 := by
      intro hh
      have hn := (hF0ann hh).2
      linarith
    have he := compensatedLimit_eq g F htail 0 x hxF
    change u x = compensatedPartial g 0 x at he
    rw [he]
    change g 0 x = 0
    rw [hinit]
    exact (hb 0).2.2.2.1 x (by linarith)
  exact ⟨A, u, hAcompact, hAin, h0A, hcoverA, hreg.1, hreg.2, hu0, huouter⟩

end OTConverse
