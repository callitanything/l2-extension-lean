module

public import KahlerExtension.Foundations.Obstacle.ObstacleBase
public import KahlerExtension.Foundations.Plurisubharmonic.MeanFailure
public import KahlerExtension.Foundations.Plurisubharmonic.RealMeanFinite

/-!
# Submean inequality for a continuous envelope

In the proof of Lemma 2.2 a bound on the envelope over a disc
bounds each minorant there as well.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {C : ℝ} {B : Set (E × ℝ)}

/-- If there is at least one constraint, zero is a minorant and the envelope is continuous, then
the envelope is itself a minorant. It is thus plurisubharmonic and satisfies all the quadratic
constraints. -/
theorem isMinorant_obstacleEnvelope (hne : B.Nonempty) (h0 : IsMinorant B C (fun _ => 0))
    (hc : Continuous (obstacleEnvelope B C)) :
    IsMinorant B C (obstacleEnvelope B C) := by
  let u : E → ℝ := obstacleEnvelope B C
  have hpsh : IsPSHOn (fun z => (u z : EReal)) univ := by
    apply isPSHOn_of_disc_mean hc.continuousOn
    intro x v hdisc
    apply obstacleEnvelope_le h0
    intro f hf
    let : ProperSpace E := FiniteDimensional.proper ℂ E
    let R : ℝ := ‖v‖ + 1
    obtain ⟨M, hM⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hf.1.continuousOn
    have hbound : ∀ z ∈ ball x R, f z ≤ M := by
      intro z hz
      exact (le_abs_self (f z)).trans (by simpa [Real.norm_eq_abs] using hM z (ball_subset_closedBall hz))
    have hdisc' : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • v ∈ ball x R := by
      intro a ha
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      dsimp [R]
      have hh := mul_le_mul_of_nonneg_right ha (norm_nonneg v)
      linarith
    have hmean := real_circle_le isOpen_ball (hf.2.1.mono (subset_univ _)) hbound hdisc'
    have hfcont : Continuous (fun a : Circle => f (x + (a : ℂ) • v)) := hf.1.comp (by fun_prop)
    have hucont : Continuous (fun a : Circle => u (x + (a : ℂ) • v)) := hc.comp (by fun_prop)
    have hi : Integrable (fun a : Circle => f (x + (a : ℂ) • v)) circleLaw := hfcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hj : Integrable (fun a : Circle => u (x + (a : ℂ) • v)) circleLaw := hucont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hle := integral_mono hi hj (fun a => hf.le_envelope hne _)
    change f x ≤ ∫ a : Circle, u (x + (a : ℂ) • v) ∂circleLaw
    exact hmean.trans hle
  refine ⟨hc, hpsh, ?_⟩
  intro z y m hy
  exact obstacleEnvelope_le h0 (fun f hf => hf.2.2 z y m hy)

end KahlerExtension
