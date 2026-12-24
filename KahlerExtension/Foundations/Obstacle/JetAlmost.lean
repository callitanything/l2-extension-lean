module

public import KahlerExtension.Foundations.Obstacle.EnvelopeGradient
public import KahlerExtension.Foundations.Obstacle.JetModel
public import Mathlib.Analysis.Calculus.Rademacher

/-!
# Second order expansion almost everywhere

For Lemma 2.2 apply Rademacher's theorem to the Lipschitz
gradient. No continuity of the second derivative is needed.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {C : ℝ}

/-- A nonnegative continuous plurisubharmonic function `u` on the whole space with centered second
differences bounded above with constant `C > 0` has a second-order expansion at almost every point
`x`: some polynomial `jetModel x c l P` satisfies `|u z - jetModel x c l P z| = o(‖z - x‖²)`. -/
theorem ae_jet_of_upper_difference (hu : Continuous u)
    (hp : IsPSHOn (fun z => (u z : EReal)) univ) (h0 : ∀ z, 0 ≤ u z)
    (hC : 0 < C) (h : HasUpperDifference C u) :
    ∀ᵐ x ∂complexVolume E, ∃ c : ℝ, ∃ l : E →L[ℝ] ℝ, ∃ P : E →L[ℝ] E →L[ℝ] ℝ,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 x, |u z - jetModel x c l P z| ≤ ε * ‖z - x‖ ^ 2 := by
  obtain ⟨hd, hL⟩ := gradient_of_upper_difference hu hp h0 hC h
  filter_upwards [hL.ae_differentiableAt (μ := complexVolume E)] with x hx
  refine ⟨u x, fderiv ℝ u x, fderiv ℝ (fderiv ℝ u) x, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, ht⟩ := taylor_second_bound_at (Eventually.of_forall hd) hx hε
  filter_upwards [ball_mem_nhds x hδ] with z hz
  have hz' := ht (z - x) (by simpa only [mem_ball, dist_eq_norm] using hz)
  rw [add_sub_cancel] at hz'
  unfold jetModel
  simp only [secondReal] at hz'
  simpa only [← sub_sub] using hz'

end KahlerExtension
