module

public import KahlerExtension.Foundations.Plurisubharmonic.Decreasing
public import KahlerExtension.Foundations.Plurisubharmonic.Local
public import KahlerExtension.Foundations.Plurisubharmonic.AddPSH

/-!
# Locally decreasing sums of plurisubharmonic functions

The tail is decreasing on each fixed ball, so the partial sums
have a pointwise limit, possibly minus infinity. The construction
is used in Lemma 6.1.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ → E → EReal}

/-- Let `g n` be plurisubharmonic functions on the whole space with `g n ≤ 0` on the ball of
radius `n` about the origin. Their partial sums converge pointwise to a plurisubharmonic function
on the whole space, whose values may be `-∞`. -/
theorem isPSHOn_series_limit (hf : ∀ n, IsPSHOn (g n) univ)
    (hg : ∀ n : ℕ, ∀ z ∈ ball (0 : E) (n : ℝ), g n z ≤ 0) :
    ∃ φ : E → EReal, IsPSHOn φ univ ∧ ∀ z, Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range n, g i z) atTop (𝓝 (φ z)) := by
  let F : ℕ → E → EReal := fun n z => ∑ i ∈ Finset.range n, g i z
  have hF (n : ℕ) : IsPSHOn (F n) univ := by
    induction n with
    | zero => simpa [F] using isPSHOn_const (0 : EReal) (by simp) (univ : Set E)
    | succ n ih =>
      have hh := ih.add (hf n)
      simpa [F, Finset.sum_range_succ] using hh
  have hanti (N : ℕ) (z : E) (hz : z ∈ ball (0 : E) (N : ℝ)) :
      Antitone (fun n : ℕ => F (n + N) z) := by
    apply antitone_nat_of_succ_le
    intro n
    have hz' : z ∈ ball (0 : E) ((n + N : ℕ) : ℝ) := by
      have hN : (N : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N n
      exact ball_subset_ball hN hz
    have hnon := hg (n + N) z hz'
    change (∑ i ∈ Finset.range (n + 1 + N), g i z) ≤ ∑ i ∈ Finset.range (n + N), g i z
    rw [show n + 1 + N = (n + N) + 1 by omega, Finset.sum_range_succ]
    calc
      _ ≤ (∑ i ∈ Finset.range (n + N), g i z) + 0 := add_le_add_right hnon _
      _ = _ := add_zero _
  have hexists (z : E) : ∃ p : EReal, Tendsto (fun n => F n z) atTop (𝓝 p) := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
    have hz : z ∈ ball (0 : E) (N : ℝ) := by simpa [mem_ball_zero_iff] using hN
    refine ⟨⨅ n, F (n + N) z, ?_⟩
    exact (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_iInf (hanti N z hz))
  choose φ hφ using hexists
  refine ⟨φ, ?_, hφ⟩
  apply IsPSHOn.of_local isOpen_univ
  intro z hz
  obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
  have hzball : z ∈ ball (0 : E) (N : ℝ) := by simpa [mem_ball_zero_iff] using hN
  refine ⟨ball (0 : E) (N : ℝ), isOpen_ball, hzball, ?_⟩
  apply isPSHOn_of_decreasing_limit (f := fun n => F (n + N))
  · intro n
    exact (hF (n + N)).mono (subset_univ _)
  · exact hanti N
  · intro x hx
    exact (hφ x).comp (tendsto_add_atTop_nat N)

end KahlerExtension
