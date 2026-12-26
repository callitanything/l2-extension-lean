module

public import OTConverse.Plane.Polar
public import OTConverse.Plane.LocalPoles.Compact

/-!
# Local and global polarity of relatively closed sets

The passage from the local witnesses of Section 2.1 to global pole functions
is needed only for relatively closed subsets of open planar sets.
-/

public section

noncomputable section

open Metric Set MeasureTheory Filter Topology KahlerExtension
open scoped ENNReal

namespace OTConverse

/-- A relatively closed polar subset of a planar open set has a global pole function. -/
theorem IsPolar.global_of_sdiff {B D : Set ℂ} (hp : IsPolar (B \ D))
    (hB : IsOpen B) (hD : IsOpen D) : IsPluripolar (B \ D) := by
  apply isPluripolar_of_open_cover
  intro z hz
  unfold IsPolar at hp
  obtain ⟨W, ψ, hW, hcW, hzW, hψ, hfin, hpole⟩ := hp z hz
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp (hW.inter hB) z ⟨hzW, hz.1⟩
  let r : ℝ := ε / 8
  have hr : 0 < r := by dsimp [r]; positivity
  have hbig : closedBall z (5 * r) ⊆ W ∩ B := by
    apply (closedBall_subset_ball (by dsimp [r]; linarith)).trans hεsub
  let P : Set ℂ := ball z (4 * r)
  let V : Set ℂ := ball z (2 * r)
  let K : Set ℂ := closedBall z r ∩ Dᶜ
  have hPW : P ⊆ W := by
    exact ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hbig).trans inter_subset_left
  have hPB : P ⊆ B := by
    exact ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hbig).trans inter_subset_right
  have hVP : V ⊆ P := ball_subset_ball (by linarith)
  have hKV : K ⊆ V := by
    intro x hx
    exact closedBall_subset_ball (by linarith : r < 2 * r) hx.1
  have hKc : IsCompact K := (isCompact_closedBall z r).inter_right hD.isClosed_compl
  have hKψ : ∀ x ∈ K, ψ x = ⊥ := by
    intro x hx
    have hxP : x ∈ P := hVP (hKV hx)
    exact hpole x ⟨hPW hxP, hPB hxP, hx.2⟩
  have hpos : complexVolume ℂ (ball z r) ≠ 0 :=
    isOpen_ball.measure_ne_zero (complexVolume ℂ) ⟨z, mem_ball_self hr⟩
  have hae := psh_ae_ne_bot_on hW hcW hψ hfin
  have hballW : ball z r ⊆ W := by
    exact (ball_subset_ball (by linarith : r ≤ 4 * r)).trans hPW
  have hae' : ∀ᵐ x ∂(complexVolume ℂ).restrict (ball z r), ψ x ≠ ⊥ := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_ball] with x hx hxr
    exact hx (hballW hxr)
  obtain ⟨y, hyr, hyfin⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos hae'
  have hyP : y ∈ P := (ball_subset_ball (by linarith : r ≤ 4 * r)) hyr
  have hne : (V \ K).Nonempty := by
    refine ⟨y, (ball_subset_ball (by linarith : r ≤ 2 * r)) hyr, ?_⟩
    intro hyK
    exact hyfin (hKψ y hyK)
  obtain ⟨M, _, hM⟩ := hψ.compact_bound (isCompact_closedBall z (5 * r))
    (hbig.trans inter_subset_left)
  have hbound : ∀ x ∈ P, ψ x ≤ (M : EReal) := by
    intro x hx
    apply hM x
    exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hx
  have hPconn : IsConnected P := (convex_ball z (4 * r)).isConnected ⟨z, mem_ball_self (by positivity)⟩
  have hVconn : IsConnected V := (convex_ball z (2 * r)).isConnected ⟨z, mem_ball_self (by positivity)⟩
  have hKpolar := compact_polar_of_local_pole isOpen_ball hPconn (hψ.mono hPW)
    ⟨y, hyP, hyfin⟩ hbound isOpen_ball hVconn (isBounded_ball) hVP hKc hKV hKψ hne
  refine ⟨ball z r, isOpen_ball, mem_ball_self hr, hKpolar.mono ?_⟩
  intro x hx
  exact ⟨ball_subset_closedBall hx.1, hx.2.2⟩

end OTConverse
