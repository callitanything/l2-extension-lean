module

public import OTConverse.Envelope.Existence
public import OTConverse.Separation.Shell
public import KahlerExtension.Foundations.Pseudoconvex.RegularBall
public import KahlerExtension.Foundations.Pseudoconvex.SublevelPC

/-!
# A ball with a compact set removed

The two geometric steps used in Theorem 1.5. Polar sections give a
connected domain. Its schlicht envelope, once it exists, contains the
outer shell and hence the entire ball. The submean inequality detects
nonextension of a smooth bump using only its values at the origin and
on the sphere of radius two.
-/

public section

noncomputable section

open Set Metric Filter Topology MeasureTheory Module KahlerExtension
open scoped ENNReal

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {A G : Set E}

/-- A compact subset of the smaller open ball, missing the origin and
polar on every line, gives a bounded domain and a presentation with
ambient domain the ball of radius three. -/
theorem presentation_ball_sdiff (hc : IsCompact A) (hs : A ⊆ ball 0 2) (h0 : (0 : E) ∉ A)
    (hp : ∀ (a : E) (L : ℂ →ₗᵢ[ℂ] E), IsPolar (sectionMap a L ⁻¹' A)) :
    IsBoundedDomain (ball 0 3 \ A) ∧ Presentation (ball 0 3 \ A) (ball 0 3) A := by
  let B := ball (0 : E) 3
  let D := B \ A
  have hne : (0 : E) ∈ B := mem_ball_self (by norm_num)
  have hB : IsBoundedDomain B :=
    ⟨isOpen_ball, (convex_ball _ _).isConnected ⟨0, hne⟩, isBounded_ball⟩
  have hD : IsOpen D := hB.isOpen.sdiff hc.isClosed
  have hpol : PolarOnLines B A := fun a L _ _ => Or.inr ((hp a L).mono inter_subset_right)
  have hg := (isRegularStrictSublevel_ball (0 : E) (by norm_num : (0 : ℝ) < 3)).isPseudoconvex
  have h : Presentation D B A :=
    ⟨hB, hg, hs.trans (ball_subset_ball (by norm_num)), fun he => h0 (he.symm ▸ hne),
      hD, hpol, rfl⟩
  have hconn := (h.lines.connected_dense hD hB.isOpen (convex_ball _ _)
    Subset.rfl ⟨0, hne, hne, h0⟩).1
  rw [inter_eq_self_of_subset_right h.subset_ambient] at hconn
  exact ⟨⟨hD, hconn, hB.isBounded.subset h.subset_ambient⟩, h⟩

/-- In dimension at least two the envelope of this punctured ball
is the full ball. -/
theorem envelope_eq_ball (hd : 2 ≤ finrank ℂ E) (hs : A ⊆ ball 0 2)
    (hD : IsBoundedDomain (ball 0 3 \ A)) (h : IsEnvelope (ball 0 3 \ A) G) :
    G = ball (0 : E) 3 := by
  have hg := (isRegularStrictSublevel_ball (0 : E) (by norm_num : (0 : ℝ) < 3)).isPseudoconvex
  refine Subset.antisymm
    (h.subset_of_pseudoconvex hD.isOpen hD.isConnected.nonempty hg sdiff_subset)
    (ball_subset_of_shell hd h.pseudoconvex ?_)
  exact fun _ hx => h.subset ⟨hx.1, fun ha => hx.2 (hs ha)⟩

/-- A function positive at the origin and zero on the sphere of
radius two cannot extend plurisubharmonically to the larger ball. -/
theorem no_extension_of_bump [Nontrivial E] (hs : A ⊆ ball 0 2) (h0 : (0 : E) ∉ A)
    {u : E → ℝ} (hu : 1 ≤ u 0) (hz : ∀ z : E, 2 ≤ ‖z‖ → u z = 0) :
    ¬ ∃ ψ : E → EReal, IsPSHOn ψ (ball 0 3) ∧ EqOn ψ (fun z => (u z : EReal)) (ball 0 3 \ A) := by
  rintro ⟨ψ, hp, he⟩
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have ha : closedBall (0 : E) 2 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  obtain ⟨M, _, hM⟩ := hp.compact_bound (isCompact_closedBall _ _) ha
  obtain ⟨v, hv⟩ := exists_norm_eq E (c := 2) (by norm_num)
  have hd (a : ℂ) (ha : ‖a‖ ≤ 1) : (0 : E) + a • v ∈ closedBall (0 : E) 2 := by
    rw [mem_closedBall, dist_zero_right, zero_add, norm_smul, hv]
    linarith
  have hmean := hp.2.2 0 v (fun a h => ha (hd a h)) M (fun a h => hM _ (hd a h))
  have hzero (a : Circle) : ψ ((0 : E) + (a : ℂ) • v) = 0 := by
    have hn : ‖(0 : E) + (a : ℂ) • v‖ = 2 := by simp [norm_smul, hv]
    have h' : (0 : E) + (a : ℂ) • v ∉ A := fun h => by
      have hl := hs h
      rw [mem_ball, dist_zero_right, hn] at hl
      exact lt_irrefl _ hl
    exact (he ⟨ha (hd a (Circle.norm_coe a).le), h'⟩).trans
      ((congrArg (fun t : ℝ => (t : EReal)) (hz _ hn.ge)).trans EReal.coe_zero)
  have hctr : (0 : E) ∈ closedBall (0 : E) 2 := mem_closedBall_self (by norm_num)
  have hpos : 0 < ψ 0 := by
    rw [he ⟨ha hctr, h0⟩]
    exact EReal.coe_pos.mpr (zero_lt_one.trans_le hu)
  simp only [deficit, hzero, lintegral_const, measure_univ, mul_one] at hmean
  exact (not_lt_of_ge hmean) (deficit_lt_deficit hpos (hM _ hctr))

end OTConverse
