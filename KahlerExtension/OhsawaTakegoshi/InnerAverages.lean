module

public import KahlerExtension.Foundations.Levi.LeviRules
public import KahlerExtension.Foundations.Averages.LocalAverage
public import KahlerExtension.Foundations.Plurisubharmonic.AddPSH

/-!
# Approximation of a weight bounded below on an open set

On a compact subset, smooth upper approximations have one common
upper bound and converge pointwise. The lower bound is allowed to
vary with the weight in Lemma 2.3.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D K : Set E} {φ : E → EReal} {b : ℝ}

/-- A plurisubharmonic φ on an open set D that is bounded below there is, on a compact subset K,
the pointwise limit of functions fₙ that are smooth on E. On K these functions satisfy fₙ ≥ φ
and have nonnegative Levi form and a common upper bound. Nothing is claimed outside K, where φ
is unrestricted. -/
theorem IsPSHOn.bounded_averages (hφ : IsPSHOn φ D) (hD : IsOpen D)
    (hb : ∀ z ∈ D, (b : EReal) ≤ φ z) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ f : ℕ → E → ℝ, ∃ B : ℝ, (∀ n, ContDiff ℝ ∞ (f n) ∧
      (∀ z ∈ K, φ z ≤ (f n z : EReal) ∧ f n z ≤ B ∧ ∀ v, 0 ≤ leviValue (f n) z v)) ∧
      ∀ z ∈ K, Tendsto (fun n => (f n z : EReal)) atTop (𝓝 (φ z)) := by
  let u := realTruncation D φ b
  have heq (z : E) (hz : z ∈ D) : (u z : EReal) = φ z := by
    rw [show u = realTruncation D φ b from rfl, hφ.realTruncation_eq b hz, max_eq_left (hb z hz)]
  let g := fun z => u z + (-b)
  have hg : IsPSHOn (fun z => (g z : EReal)) D := by
    simp only [g, EReal.coe_add]
    exact (hφ.realTruncation_psh b).add (isPSHOn_const _ (EReal.coe_lt_top _) _)
  have h0 (z : E) (hz : z ∈ D) : 0 ≤ g z := by
    have hh : (b : EReal) ≤ (u z : EReal) := (heq z hz).symm ▸ hb z hz
    have : b ≤ u z := by exact_mod_cast hh
    dsimp [g]
    linarith
  obtain ⟨f, B, hf, _, hlim⟩ := local_averages hD hg h0 hK hKD
  refine ⟨fun n z => f n z + b, B + b, ?_, ?_⟩
  · intro n
    refine ⟨(hf n).1.add contDiff_const, ?_⟩
    intro z hz
    obtain ⟨hlo, hhi, hpos⟩ := (hf n).2 z hz
    refine ⟨?_, add_le_add_left hhi _, ?_⟩
    · rw [← heq z (hKD hz)]
      apply EReal.coe_le_coe_iff.mpr
      dsimp [g] at hlo
      linarith
    · intro w
      rw [leviValue_add ((hf n).1.of_le (by simp)).contDiffAt contDiffAt_const,
        leviValue_const, add_zero]
      exact hpos w
  · intro z hz
    rw [← heq z (hKD hz)]
    apply continuous_coe_real_ereal.continuousAt.tendsto.comp
    simpa only [g, add_assoc, neg_add_cancel, add_zero] using (hlim z hz).add_const b

end KahlerExtension
