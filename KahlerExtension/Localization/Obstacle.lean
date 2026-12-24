module

public import KahlerExtension.Foundations.MongeAmpere.SmoothCapacity

/-!
# The compact obstacle and its protected interior

These sets play the roles of the two sets in (4.1) and their
compact neighborhood. The levels are shifted for a fixed positive
superlevel in Proposition 4.1.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] {D : Set E} {θ γ : E → ℝ} {p : E} {r : ℝ} {q β : E → ℝ}
  {t : ℝ}

/-- Let D be open, t > 0, and let q be continuous on the closed ball. Let θ and γ be functions
with compact support in the open ball, γ and β continuous, γ = 1 on the support of θ, and suppose
that θ = 1 and β = 1 at the points of the closed ball outside D where q ≥ t. Then there are
compact sets J ⊆ interior A and A in the open ball such that J contains the points outside D with
q ≥ 4t, the points of the support of θ outside J lie in D with q ≥ t, and at each point of A
either q ≤ 2t or β ≥ 3/4. -/
theorem capacity_obstacle (hD : IsOpen D) (ht : 0 < t)
    (hq : ContinuousOn q (closedBall p r))
    (hθ : HasCompactSupport θ) (hs : tsupport θ ⊆ ball p r)
    (hγ : Continuous γ) (hc : HasCompactSupport γ) (hr : tsupport γ ⊆ ball p r)
    (hγθ : ∀ z ∈ tsupport θ, γ z = 1)
    (hβ : Continuous β)
    (hhigh : ∀ z ∈ closedBall p r, z ∉ D → t ≤ q z → θ z = 1 ∧ β z = 1) :
    ∃ A J : Set E, IsCompact A ∧ A ⊆ ball p r ∧ IsCompact J ∧ J ⊆ interior A ∧
      (∀ z ∈ closedBall p r, z ∉ D → 4 * t ≤ q z → z ∈ J) ∧
      (∀ z ∈ tsupport θ, z ∉ J → z ∈ D ∧ t ≤ q z) ∧
      ∀ z ∈ A, q z ≤ 2 * t ∨ 3 / 4 ≤ β z := by
  let Q₁ := closedBall p r ∩ q ⁻¹' Iic t
  let Q₂ := closedBall p r ∩ q ⁻¹' Iic (2 * t)
  let P := β ⁻¹' Ici (3 / 4 : ℝ)
  let A := tsupport γ ∩ (Q₂ ∪ P)
  let J := tsupport θ ∩ (Dᶜ ∪ Q₁)
  have hQ₁ : IsClosed Q₁ := hq.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  have hQ₂ : IsClosed Q₂ := hq.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  have hP : IsClosed P := isClosed_Ici.preimage hβ
  have hAc : IsCompact A := hc.inter_right (hQ₂.union hP)
  have hJc : IsCompact J := hθ.inter_right (hD.isClosed_compl.union hQ₁)
  have hAi : A ⊆ ball p r := fun _ hz => hr hz.1
  have hJs : J ⊆ interior A := by
    intro z hz
    have hzball := hs hz.1
    have hγz : γ z = 1 := hγθ z hz.1
    have hγn : ∀ᶠ y in 𝓝 z, y ∈ tsupport γ := by
      have hn : ∀ᶠ y in 𝓝 z, γ y ≠ 0 :=
        hγ.continuousAt.eventually_ne (by rw [hγz]; norm_num)
      filter_upwards [hn] with y hy
      exact subset_tsupport γ hy
    have hball : ∀ᶠ y in 𝓝 z, y ∈ ball p r := isOpen_ball.mem_nhds hzball
    have hqn : ∀ᶠ y in 𝓝 z, q y ≤ 2 * t ∨ 3 / 4 ≤ β y := by
      by_cases hqt : q z ≤ t
      · have hqz : ContinuousAt q z := hq.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hzball) ball_subset_closedBall)
        have hn : ∀ᶠ y in 𝓝 z, q y < 2 * t := hqz (Iio_mem_nhds (by linarith))
        filter_upwards [hn] with y hy
        exact Or.inl hy.le
      · have hzD : z ∉ D := by
          rcases hz.2 with h | h
          · exact h
          · exact False.elim (hqt h.2)
        have hbz : β z = 1 := (hhigh z (ball_subset_closedBall hzball) hzD (le_of_not_ge hqt)).2
        have hn : ∀ᶠ y in 𝓝 z, (3 / 4 : ℝ) < β y :=
          hβ.continuousAt (Ioi_mem_nhds (by rw [hbz]; norm_num))
        filter_upwards [hn] with y hy
        exact Or.inr hy.le
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hγn, hball, hqn] with y hyγ hyball hyq
    refine ⟨hyγ, ?_⟩
    rcases hyq with h | h
    · exact Or.inl ⟨ball_subset_closedBall hyball, h⟩
    · exact Or.inr h
  refine ⟨A, J, hAc, hAi, hJc, hJs, ?_, ?_, ?_⟩
  · intro z hz hzD hzq
    have hhighz := hhigh z hz hzD (by linarith)
    have hzθ : z ∈ tsupport θ := subset_tsupport θ (by change θ z ≠ 0; rw [hhighz.1]; norm_num)
    exact ⟨hzθ, Or.inl hzD⟩
  · intro z hz hzJ
    have hzD : z ∈ D := by
      by_contra hn
      exact hzJ ⟨hz, Or.inl hn⟩
    have hzq : t ≤ q z := by
      by_contra hn
      apply hzJ
      exact ⟨hz, Or.inr ⟨ball_subset_closedBall (hs hz), le_of_lt (lt_of_not_ge hn)⟩⟩
    exact ⟨hzD, hzq⟩
  · intro z hz
    rcases hz.2 with h | h
    · exact Or.inl h.2
    · exact Or.inr h

end KahlerExtension
