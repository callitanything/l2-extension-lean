module

public import KahlerExtension.Foundations.MongeAmpere.SmoothCapacity

/-!
# Reduction to one compact superlevel

The compactness and countable union reduction of Proposition 4.1
uses the negative boundary condition. Each compact superlevel
will be tested with a different metric cutoff.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E} {p : E} {r : ℝ} {q : E → ℝ}

/-- Let D be open and q continuous on the closed ball, negative at boundary points outside D. If
for every t > 0 each compact subset of the open ball that lies outside D and on which q ≥ 4t is
pluripolar, then the set of points of the open ball outside D where q > 0 is pluripolar. -/
theorem polar_of_compact_levels (hD : IsOpen D)
    (hq : ContinuousOn q (closedBall p r))
    (hb : ∀ z ∈ sphere p r, z ∉ D → q z < 0)
    (h : ∀ t : ℝ, 0 < t → ∀ S : Set E, IsCompact S → S ⊆ ball p r →
      (∀ z ∈ S, z ∉ D ∧ 4 * t ≤ q z) → IsPluripolar S) :
    IsPluripolar {z | z ∈ ball p r ∧ z ∉ D ∧ 0 < q z} := by
  let τ : ℕ → ℝ := fun n => 1 / (4 * ((n : ℝ) + 1))
  let K : ℕ → Set E := fun n => (closedBall p r ∩ q ⁻¹' Ici (4 * τ n)) ∩ Dᶜ
  have hτ (n : ℕ) : 0 < τ n := by dsimp [τ]; positivity
  have hKc (n : ℕ) : IsCompact (K n) := by
    have hc : IsClosed (K n) :=
      (hq.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici).inter hD.isClosed_compl
    exact (isCompact_closedBall p r).of_isClosed_subset hc (fun _ hz => hz.1.1)
  have hKs (n : ℕ) : K n ⊆ ball p r := by
    intro z hz
    have hzle : dist z p ≤ r := hz.1.1
    have hzlt : dist z p < r := by
      by_contra hn
      have he : dist z p = r := le_antisymm hzle (le_of_not_gt hn)
      have hbz := hb z he hz.2
      have ht := hτ n
      have hqz : 4 * τ n ≤ q z := hz.1.2
      linarith
    exact hzlt
  have hp (n : ℕ) : IsPluripolar (K n) := by
    apply h (τ n) (hτ n) (K n) (hKc n) (hKs n)
    intro z hz
    exact ⟨hz.2, hz.1.2⟩
  apply (isPluripolar_iUnion hp).mono
  intro z hz
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hz.2.2
  apply mem_iUnion.mpr
  refine ⟨n, ⟨⟨ball_subset_closedBall hz.1, ?_⟩, hz.2.1⟩⟩
  have he : 4 * τ n = 1 / ((n : ℝ) + 1) := by
    dsimp [τ]
    have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [he]
  exact hn.le

end KahlerExtension
