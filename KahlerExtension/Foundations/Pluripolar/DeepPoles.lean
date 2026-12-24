module

public import KahlerExtension.Foundations.Pluripolar.LowerSeries
public import KahlerExtension.Foundations.Pluripolar.PoleLoss
public import KahlerExtension.Foundations.Pluripolar.CountablePolar

/-!
# A global pole with a finite value

The summable peak errors in the proof of Lemma 2.2
prevent an identically infinite limit.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {F : Set E} {p : E}

/-- Let Gₙ be finite plurisubharmonic functions on `E` that are nonpositive on the ball of radius 8
about `p` and on the ball of radius n about 0. If every Gₙ is at most -1/8 on `F` and at least -2⁻ⁿ
at some point of the closed unit ball about `p`, then `F` is pluripolar. -/
theorem isPluripolar_of_negative_series {G : ℕ → E → ℝ}
    (hG : ∀ n, IsPSHOn (fun z => (G n z : EReal)) univ)
    (hupper : ∀ n, ∀ z ∈ ball p 8, G n z ≤ 0)
    (hballs : ∀ n : ℕ, ∀ z ∈ ball (0 : E) (n : ℝ), G n z ≤ 0)
    (hpole : ∀ n, ∀ z ∈ F, G n z ≤ -(1 / 8))
    (hpeak : ∀ n, ∃ x ∈ closedBall p 1, -((1 / 2 : ℝ) ^ n) ≤ G n x) :
    IsPluripolar F := by
  obtain ⟨y, L, hL⟩ := partial_sum_lower hG hupper hpeak
  obtain ⟨φ, hφ, hlim⟩ := isPSHOn_series_limit hG (fun n z hz => by
    exact_mod_cast hballs n z hz)
  refine ⟨φ, hφ, ?_, ?_⟩
  · refine ⟨y, ?_⟩
    have hlower : (L : EReal) ≤ φ y := ge_of_tendsto (hlim y) (Filter.Eventually.of_forall hL)
    intro hh
    rw [hh] at hlower
    simp at hlower
  · intro z hz
    have hbot := partial_sums_to_bot (fun n => hpole n z hz)
    exact tendsto_nhds_unique (hlim z) hbot

end KahlerExtension
