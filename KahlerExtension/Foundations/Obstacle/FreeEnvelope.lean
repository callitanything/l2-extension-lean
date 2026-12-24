module

public import KahlerExtension.Foundations.Obstacle.CapBarrier
public import KahlerExtension.Foundations.Obstacle.FreeComparison
public import KahlerExtension.Foundations.Obstacle.EnvelopeDifference
public import KahlerExtension.Foundations.Obstacle.ContinuousEnvelope
public import KahlerExtension.Foundations.Obstacle.EnvelopePSH
public import KahlerExtension.Foundations.Obstacle.PatchTest

/-!
# Construction of a continuous envelope with a comparison property

The quadratic coefficient in Lemma 2.2 can be enlarged according
to the distance from the inner compact to the exterior. The
choice of the inner sphere is unaffected.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {F : Set E} {s : ℝ} {p : E} {r t : ℝ} {A : Set E} {R H τ : ℝ}

/-- Let the radii `0 < t < R < s < r < H` and `τ > 0` satisfy the inequalities of
`exists_barrier_scale`, let `A ⊆ ball p t`, and let `F` be a compact subset of the interior of
`A`. For some `C > 0` there is a nonnegative continuous plurisubharmonic function `u` on the whole
space with second differences bounded above with constant `C`, with `u ≤ 1` on `closedBall p r`,
`u ≥ 1/2` on the sphere of radius `s`, `u = 0` on `F`, and the comparison property
`HasFreeComparison` on the complement of `A`. -/
theorem exists_free_envelope (ht : 0 < t) (htR : t < R) (hRs : R < s)
    (hs : s < r) (hr : r < H) (hτ : 0 < τ)
    (hτH : τ * (H ^ 2 - R ^ 2) ≤ 1) (hτs : 1 / 2 ≤ τ * (s ^ 2 - R ^ 2))
    (hAt : A ⊆ ball p t) (hF : IsCompact F) (hFA : F ⊆ interior A) :
    ∃ C : ℝ, 0 < C ∧ ∃ u : E → ℝ, Continuous u ∧
      IsPSHOn (fun z => (u z : EReal)) univ ∧ HasUpperDifference C u ∧
      (∀ z, 0 ≤ u z) ∧ (∀ z ∈ closedBall p r, u z ≤ 1) ∧
      (∀ z ∈ sphere p s, 1 / 2 ≤ u z) ∧ (∀ z ∈ F, u z = 0) ∧
      HasFreeComparison Aᶜ u := by
  have hFt : F ⊆ ball p t := hFA.trans (interior_subset.trans hAt)
  obtain ⟨c, hc, hrad⟩ := radial_minorant hFt ht htR (hRs.trans hs) hr hτ hτH
  obtain ⟨d, hd, hdist⟩ := exists_free_distance hF hFA
  let C : ℝ := max c (1 / d ^ 2)
  let B : Set (E × ℝ) := {z | (z.1 ∈ F ∧ z.2 = 0) ∨ (z.1 ∈ closedBall p r ∧ z.2 = 1)}
  let f : E → ℝ := fun z => τ * (‖z - p‖ ^ 2 - R ^ 2)
  have hC : 0 < C := lt_of_lt_of_le hc (le_max_left _ _)
  have hcle : c ≤ C := le_max_left _ _
  have hrad' : IsMinorant B C f := by
    refine ⟨hrad.1, hrad.2.1, ?_⟩
    intro z y m hy
    have hh := hrad.2.2 z y m hy
    have hm := mul_le_mul_of_nonneg_right hcle (sq_nonneg ‖z - y‖)
    linarith
  have h0 : IsMinorant B C (fun _ => 0) := by
    refine ⟨continuous_const, ?_, ?_⟩
    · simpa using isPSHOn_const (0 : EReal) (by simp) (univ : Set E)
    · intro z y m hy
      have hm : 0 ≤ m := by rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
      have hh : 0 ≤ C * ‖z-y‖ ^ 2 := mul_nonneg hC.le (sq_nonneg _)
      linarith
  have hne : B.Nonempty := by
    refine ⟨(p, 1), Or.inr ⟨?_, rfl⟩⟩
    have hr0 : 0 ≤ r := by linarith
    simpa using hr0
  let u := obstacleEnvelope B C
  have hdiff : HasUpperDifference C u := obstacleEnvelope_difference hne h0
  have hcont : Continuous u := continuous_obstacleEnvelope hne h0 hdiff
  have hminor : IsMinorant B C u := isMinorant_obstacleEnvelope hne h0 hcont
  refine ⟨C, hC, u, hcont, hminor.2.1, hdiff, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact h0.le_envelope hne z
  · intro z hz
    have hh := hminor.2.2 z z 1 (show (z, (1 : ℝ)) ∈ B from Or.inr ⟨hz, rfl⟩)
    simpa using hh
  · intro z hz
    have hh := hrad'.le_envelope hne z
    have hnorm : ‖z - p‖ = s := by simpa [mem_sphere, dist_eq_norm] using hz
    dsimp [f] at hh
    rw [hnorm] at hh
    linarith
  · intro z hz
    have hlo : 0 ≤ u z := h0.le_envelope hne z
    have hhi := hminor.2.2 z z 0 (show (z, (0 : ℝ)) ∈ B from Or.inl ⟨hz, rfl⟩)
    have hhi' : u z ≤ 0 := by simpa using hhi
    exact le_antisymm hhi' hlo
  · intro x ρ hρ hx q hq hp hq1 hqbd
    apply obstacleEnvelope_compare hminor hne hρ hq hp ?_ hqbd
    intro z hz y m hym
    have hzA : z ∉ A := hx (ball_subset_closedBall hz)
    rcases hym with ⟨hy, rfl⟩ | ⟨hy, rfl⟩
    · have hdy := hdist z hzA y hy
      have hds : d ^ 2 ≤ ‖z - y‖ ^ 2 := by nlinarith [norm_nonneg (z - y)]
      have hdiv : 1 ≤ (1 / d ^ 2) * ‖z - y‖ ^ 2 := by
        have hpos : 0 < d ^ 2 := sq_pos_of_pos hd
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos]
        linarith
      have hC' : 1 / d ^ 2 ≤ C := le_max_right _ _
      have hh := mul_le_mul_of_nonneg_right hC' (sq_nonneg ‖z-y‖)
      linarith [hq1 z hz]
    · have hh : 0 ≤ C * ‖z-y‖ ^ 2 := mul_nonneg hC.le (sq_nonneg _)
      linarith [hq1 z hz]

end KahlerExtension
