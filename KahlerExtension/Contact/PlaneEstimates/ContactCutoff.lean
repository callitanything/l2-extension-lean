module

public import KahlerExtension.Localization.ContactLevel
public import KahlerExtension.Localization.CoreRadius
public import KahlerExtension.Foundations.MongeAmpere.RadialCut
public import KahlerExtension.Contact.Configuration.ContactBall

/-!
# A common cutoff before slicing

In Lemma 6.1 choose the small ball and the compact transition
set in the ambient space before choosing any two-plane. The level
is one third of the contact value.
-/

public section

noncomputable section

open Set Metric Topology Filter
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {G U : Set E} {p : E} {r : ℝ} {q : E → ℝ}

/-- For a contact ball of radius r and an open set `G` there are a radius ρ < r and a smooth
function θ with values in [0, 1] and compact support in the ball, such that θ = 1 and q ≥ 2 q(p) /
3 on the closed ball of radius ρ. The part of the support of dθ where q ≥ q(p) / 3 is compact and
lies in `G`. -/
theorem IsContactBall.cutoff (h : IsContactBall U G p r q) (hG : IsOpen G) :
    ∃ (ρ : ℝ) (θ : E → ℝ), 0 < ρ ∧ ρ < r ∧
      ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ ball p r ∧
      (∀ z, θ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ closedBall p ρ, θ z = 1 ∧ 2 * (q p / 3) ≤ q z) ∧
      IsCompact (tsupport (fderiv ℝ θ) ∩ {z | q p / 3 ≤ q z}) ∧
      tsupport (fderiv ℝ θ) ∩ {z | q p / 3 ≤ q z} ⊆ G := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨hpU, hpG, hr, hrU, hq, hqp, hboundary, hplanes⟩ := h
  have hqcont : ContinuousOn q (closedBall p r) := by
    intro z hz
    exact ((hq z hz).self_of_nhds.continuousAt).continuousWithinAt
  have hbs : ∀ z ∈ sphere p r, z ∉ G → q z < q p / 3 := by
    intro z hz hzg
    have hh := hboundary z hz hzg
    linarith
  obtain ⟨a, ha, har, hcore⟩ := compact_core_radius hG hr hqcont hbs
  obtain ⟨θ, hθ, hθc, hθs, hθb, hθone, hθd⟩ := radial_cutoff p ha har
  have hqpcont : ContinuousAt q p := (hq p (mem_closedBall_self hr.le)).self_of_nhds.continuousAt
  obtain ⟨ρ, hρ, hρa, hρq⟩ := contact_level_ball ha hqpcont (show 2 * (q p / 3) < q p by linarith)
  obtain ⟨hcompact, hsub⟩ := contact_level_compact hθc hθs hθd hqcont hcore
  refine ⟨ρ, θ, hρ, lt_trans hρa har, hθ, hθc, hθs, hθb, ?_, hcompact, hsub⟩
  intro z hz
  exact ⟨hθone ((closedBall_subset_closedBall hρa.le) hz), hρq z hz⟩

end KahlerExtension
