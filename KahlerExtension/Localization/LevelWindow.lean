module

public import KahlerExtension.Foundations.MongeAmpere.RadialCut
public import KahlerExtension.Localization.ContactLevel
public import KahlerExtension.Localization.CoreRadius

/-!
# Nested cutoffs for a positive level

The level, both cutoff functions and the compact transition set
in Proposition 4.1 are fixed before the metric cutoff index.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {D : Set E} {p : E} {r : ℝ} {q : E → ℝ} {t : ℝ}

/-- Let D be open and q continuous on the closed ball with q < t at boundary points outside D.
Then there are nonnegative C² cutoffs θ and γ with compact support in the open ball and a compact
F ⊆ D such that θ = 1 at the points of the closed ball outside D with q ≥ t, γ = 1 on the support
of θ, and the part of the support of dθ where q ≥ t lies in F. -/
theorem smooth_level_window (hD : IsOpen D) (hr : 0 < r)
    (hq : ContinuousOn q (closedBall p r))
    (hb : ∀ z ∈ sphere p r, z ∉ D → q z < t) :
    ∃ (θ γ : E → ℝ) (F : Set E),
      ContDiff ℝ 2 θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ ball p r ∧
      (∀ z, 0 ≤ θ z) ∧ (∀ z ∈ closedBall p r, z ∉ D → t ≤ q z → θ z = 1) ∧
      ContDiff ℝ 2 γ ∧ HasCompactSupport γ ∧ tsupport γ ⊆ ball p r ∧
      (∀ z, 0 ≤ γ z) ∧ (∀ z ∈ tsupport θ, γ z = 1) ∧
      IsCompact F ∧ F ⊆ D ∧ tsupport (fderiv ℝ θ) ∩ {z | t ≤ q z} ⊆ F := by
  obtain ⟨a, ha, har, hcore⟩ := compact_core_radius hD hr hq hb
  let b := (a + r) / 2
  have hab : a < b := by dsimp [b]; linarith
  have hbr : b < r := by dsimp [b]; linarith
  have hb0 : 0 < b := lt_trans ha hab
  obtain ⟨θ, hθ, hθc, hθs, hθ0, hθone, hθder⟩ := radial_cutoff p ha hab
  obtain ⟨γ, hγ, hγc, hγs, hγ0, hγone, _⟩ := radial_cutoff p hb0 hbr
  have hθsr : tsupport θ ⊆ ball p r := hθs.trans (ball_subset_ball (le_of_lt hbr))
  have hF := contact_level_compact hθc hθsr hθder hq hcore
  refine ⟨θ, γ, tsupport (fderiv ℝ θ) ∩ {z | t ≤ q z},
    hθ.of_le (by simp), hθc, hθsr, (fun z => (hθ0 z).1), ?_,
    hγ.of_le (by simp), hγc, hγs, (fun z => (hγ0 z).1), ?_, hF.1, hF.2, Subset.rfl⟩
  · intro z hz hzD hzq
    apply hθone
    change dist z p ≤ a
    by_contra hn
    exact hzD (hcore z hz (le_of_lt (lt_of_not_ge hn)) hzq)
  · intro z hz
    apply hγone
    exact ball_subset_closedBall (hθs hz)

end KahlerExtension
