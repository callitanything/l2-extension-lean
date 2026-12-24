module

public import KahlerExtension.Foundations.Obstacle.ObstacleBase

/-!
# Continuity from a second difference estimate

For Lemma 2.2 the supremum is lower semicontinuous.
A lower bound at the reflected point provides the upper bound.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {C : ℝ} {B : Set (E × ℝ)}

/-- If there is at least one constraint, zero is a minorant, and the envelope has centered second
differences bounded above with constant `C`, then the envelope is continuous. -/
theorem continuous_obstacleEnvelope (hne : B.Nonempty) (h0 : IsMinorant B C (fun _ => 0))
    (hu : HasUpperDifference C (obstacleEnvelope B C)) :
    Continuous (obstacleEnvelope B C) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let V := obstacleEnvelope B C
  obtain ⟨a, ⟨f, hf, ha⟩, hnear⟩ := exists_lt_of_lt_csSup
    (show {t : ℝ | ∃ f : E → ℝ, IsMinorant B C f ∧ t = f x}.Nonempty from
      ⟨0, fun _ => 0, h0, rfl⟩)
    (show V x - ε / 4 < sSup {t : ℝ | ∃ f : E → ℝ, IsMinorant B C f ∧ t = f x} from by
      change V x - ε / 4 < V x
      linarith)
  rw [ha] at hnear
  have hfc : Continuous f := hf.1
  have hfnear : ∀ᶠ y in 𝓝 x, f x - ε / 4 < f y :=
    hfc.continuousAt (Ioi_mem_nhds (by linarith))
  have href : Continuous (fun y : E => x - (y - x)) := continuous_const.sub (continuous_id.sub continuous_const)
  have hrefx : (fun y : E => x - (y - x)) x = x := by simp
  have hfref : ∀ᶠ y in 𝓝 x, f x - ε / 4 < f (x - (y - x)) := by
    have ht : Tendsto (fun y : E => x - (y - x)) (𝓝 x) (𝓝 x) := by
      simpa [hrefx] using (href.continuousAt.tendsto : Tendsto _ (𝓝 x) (𝓝 (x - (x - x))))
    exact ht.eventually hfnear
  have hterm : Continuous (fun y : E => 2 * C * ‖y - x‖ ^ 2) := by fun_prop
  have hsmall : ∀ᶠ y in 𝓝 x, 2 * C * ‖y - x‖ ^ 2 < ε / 2 := by
    have ht : Tendsto (fun y : E => 2 * C * ‖y - x‖ ^ 2) (𝓝 x) (𝓝 0) := by
      simpa using (hterm.continuousAt.tendsto : Tendsto _ (𝓝 x) (𝓝 (2 * C * ‖x - x‖ ^ 2)))
    exact ht.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (hfnear.and (hfref.and hsmall))
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  have hy' : y ∈ ball x δ := by simpa [mem_ball, dist_comm] using hy
  obtain ⟨hfy, hfr, hsmall'⟩ := hδsub hy'
  have hlow := hf.le_envelope hne y
  have hreflo := hf.le_envelope hne (x - (y - x))
  have hdiff := hu x (y - x)
  have hyx : x + (y - x) = y := by abel
  rw [hyx] at hdiff
  rw [Real.dist_eq, abs_sub_lt_iff]
  change V y - V x < ε ∧ V x - V y < ε
  constructor <;> linarith

end KahlerExtension
