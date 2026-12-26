module

public import KahlerExtension.Foundations.Pseudoconvex.Basic
public import KahlerExtension.Foundations.Plurisubharmonic.MeanBound
public import OTConverse.Separation.Shell.Geometry
public import OTConverse.Separation.Shell.DiscBound

/-!
# Filling a spherical shell

For Theorem 1.5 we use that a pseudoconvex open set in dimension at
least two containing the outer shell of a ball contains the whole ball.
-/

public section

noncomputable section

open Metric Set Filter Topology Module KahlerExtension
open scoped InnerProductSpace

namespace OTConverse

/-- A pseudoconvex open set containing the shell of radii two and three
contains the open ball of radius three. -/
theorem ball_subset_of_shell {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (hd : 2 ≤ finrank ℂ E)
    {G : Set E} (hp : IsPseudoconvex G) (hs : ball (0 : E) 3 \ ball 0 2 ⊆ G) :
    ball (0 : E) 3 ⊆ G := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨hG, u, hu, hpsh, hexh⟩ := hp
  by_contra hnot
  obtain ⟨q, hq3, hqG⟩ := not_subset.mp hnot
  have hq2 : q ∈ closedBall (0 : E) 2 := by
    by_contra hn
    apply hqG
    apply hs
    refine ⟨hq3, ?_⟩
    intro hqball
    exact hn (ball_subset_closedBall hqball)
  let K : Set E := closedBall (0 : E) 2 ∩ Gᶜ
  have hKc : IsCompact K := (isCompact_closedBall (0 : E) 2).inter_right hG.isClosed_compl
  have hKne : K.Nonempty := ⟨q, hq2, hqG⟩
  obtain ⟨p, hpK, hpmax⟩ := hKc.exists_isMaxOn hKne (continuous_norm.continuousOn)
  have hpG : p ∉ G := hpK.2
  let ρ : ℝ := ‖p‖
  have hρ0 : 0 ≤ ρ := norm_nonneg p
  have hρ2 : ρ < 2 := by
    have hle : ρ ≤ 2 := by simpa [ρ, mem_closedBall, dist_zero_right] using hpK.1
    by_contra hn
    have heq : ρ = 2 := le_antisymm hle (le_of_not_gt hn)
    apply hpG
    apply hs
    constructor
    · change dist p 0 < 3
      norm_num [dist_zero_right, ← show ρ = ‖p‖ from rfl, heq]
    · change ¬ dist p 0 < 2
      simp [dist_zero_right, ← show ρ = ‖p‖ from rfl, heq]
  have habove (z : E) (hl : ρ < ‖z‖) (hu3 : ‖z‖ < 3) : z ∈ G := by
    by_contra hzG
    have hz2 : ‖z‖ ≤ 2 := by
      by_contra hznot
      have hzbig : 2 < ‖z‖ := lt_of_not_ge hznot
      apply hzG
      apply hs
      constructor
      · simpa [mem_ball, dist_zero_right] using hu3
      · simpa [mem_ball, dist_zero_right, not_lt] using hzbig.le
    have hzK : z ∈ K := ⟨by simpa [mem_closedBall, dist_zero_right] using hz2, hzG⟩
    have hzmax : ‖z‖ ≤ ‖p‖ := hpmax hzK
    exact (not_le_of_gt hl) hzmax
  obtain ⟨w, v, hw, hv, hwv, hpframe⟩ := exists_unit_orthogonal_frame hd p
  let C : Set E := closedBall (0 : E) (11 / 4) ∩ {z | ρ ^ 2 + 1 ≤ ‖z‖ ^ 2}
  have hC : IsCompact C := (isCompact_closedBall (0 : E) (11 / 4)).inter_right
    (isClosed_le continuous_const (continuous_norm.pow 2))
  have hCG : C ⊆ G := by
    intro z hz
    have hzupper : ‖z‖ ≤ 11 / 4 := by simpa [mem_closedBall, dist_zero_right] using hz.1
    have hzlower : ρ < ‖z‖ := by
      have hzsq : ρ ^ 2 + 1 ≤ ‖z‖ ^ 2 := hz.2
      have hz0 := norm_nonneg z
      nlinarith [sq_nonneg (‖z‖ - ρ)]
    apply habove z hzlower
    linarith
  obtain ⟨M, _, hM⟩ := hpsh.compact_bound hC hCG
  let t : ℕ → ℝ := fun n => ρ + (1 / 4 : ℝ) / ((n : ℝ) + 1)
  have ht (n : ℕ) : ρ < t n ∧ t n ≤ ρ + 1 / 4 := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hd0 : 0 < (n : ℝ) + 1 := by positivity
    constructor
    · dsimp [t]
      have hh : 0 < (1 / 4 : ℝ) / ((n : ℝ) + 1) := div_pos (by norm_num) hd0
      linarith
    · dsimp [t]
      have hh : (1 / 4 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 4 := by
        rw [div_le_iff₀ hd0]
        nlinarith
      linarith
  have hdisc (n : ℕ) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) : t n • w + ζ • v ∈ G := by
    have htn : 0 < t n := lt_of_le_of_lt hρ0 (ht n).1
    have hn : ‖t n • w + ζ • v‖ ^ 2 = (t n) ^ 2 + ‖ζ‖ ^ 2 :=
      norm_sq_orthogonal_disc hw hv hwv (t n) ζ
    have hzn : 0 ≤ ‖t n • w + ζ • v‖ := norm_nonneg _
    have hζ0 := norm_nonneg ζ
    have hlt : ρ < ‖t n • w + ζ • v‖ := by
      have htlo := (ht n).1
      nlinarith [sq_nonneg ‖ζ‖]
    have hupper : ‖t n • w + ζ • v‖ < 3 := by
      have htupper : t n < 9 / 4 := by linarith [(ht n).2]
      nlinarith [sq_nonneg (3 - ‖t n • w + ζ • v‖), sq_nonneg (1 - ‖ζ‖)]
    exact habove _ hlt hupper
  have hcircle (n : ℕ) (ζ : Circle) : t n • w + (ζ : ℂ) • v ∈ C := by
    have hζ : ‖(ζ : ℂ)‖ = 1 := by simp
    have hn := norm_sq_orthogonal_disc hw hv hwv (t n) (ζ : ℂ)
    rw [hζ] at hn
    have htn : 0 < t n := lt_of_le_of_lt hρ0 (ht n).1
    have htupper : t n < 9 / 4 := by linarith [(ht n).2]
    have hzn := norm_nonneg (t n • w + (ζ : ℂ) • v)
    constructor
    · change dist (t n • w + (ζ : ℂ) • v) 0 ≤ 11 / 4
      rw [dist_zero_right]
      nlinarith [sq_nonneg ((11 / 4 : ℝ) - ‖t n • w + (ζ : ℂ) • v‖)]
    · change ρ ^ 2 + 1 ≤ ‖t n • w + (ζ : ℂ) • v‖ ^ 2
      have htlo := (ht n).1
      nlinarith
  have hcenter (n : ℕ) : u (t n • w) ≤ M := by
    apply psh_disc_center_le hpsh (hdisc n)
    intro ζ
    exact EReal.coe_le_coe_iff.mp (hM _ (hcircle n ζ))
  have htn : Tendsto t atTop (𝓝 ρ) := by
    have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      Filter.tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
        tendsto_natCast_atTop_atTop
    have hfrac : Tendsto (fun n : ℕ => (1 / 4 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa [t] using tendsto_const_nhds.add hfrac
  have hlim : Tendsto (fun n => t n • w) atTop (𝓝 p) := by
    rw [hpframe]
    exact htn.smul tendsto_const_nhds
  let A : Set E := {z ∈ G | u z ≤ M}
  have hAc : IsClosed A := (hexh M).isClosed
  have hmem (n : ℕ) : t n • w ∈ A := by
    refine ⟨?_, hcenter n⟩
    simpa using hdisc n 0 (by simp)
  have hpA : p ∈ A := hAc.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem)
  exact hpG hpA.1

end OTConverse
