module

public import KahlerExtension.Foundations.Obstacle.TranslateMinorant

/-!
# The envelope has bounded second differences

To construct the smooth test in Lemma 2.2 combine two
minorants by their maximum before taking a symmetric average.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {C : ℝ} {B : Set (E × ℝ)}

/-- If there is at least one constraint and zero is a minorant, then the envelope satisfies
`u (x + h) + u (x - h) ≤ 2 u x + 2 C ‖h‖²` for all `x` and `h`, where `C` is the coefficient of
the quadratic constraints. -/
theorem obstacleEnvelope_difference (hne : B.Nonempty) (h0 : IsMinorant B C (fun _ => 0)) :
    HasUpperDifference C (obstacleEnvelope B C) := by
  intro x h
  have hbound (f : E → ℝ) (hf : IsMinorant B C f) (g : E → ℝ) (hg : IsMinorant B C g) :
      f (x + h) + g (x - h) ≤ 2 * obstacleEnvelope B C x + 2 * C * ‖h‖ ^ 2 := by
    have hh := ((hf.max hg).translate_average h).le_envelope hne x
    have h₁ := le_max_left (f (x + h)) (g (x + h))
    have h₂ := le_max_right (f (x - h)) (g (x - h))
    linarith
  have hright (f : E → ℝ) (hf : IsMinorant B C f) :
      obstacleEnvelope B C (x - h) ≤ 2 * obstacleEnvelope B C x + 2 * C * ‖h‖ ^ 2 - f (x + h) := by
    apply obstacleEnvelope_le h0
    intro g hg
    linarith [hbound f hf g hg]
  have hleft : obstacleEnvelope B C (x + h) ≤
      2 * obstacleEnvelope B C x + 2 * C * ‖h‖ ^ 2 - obstacleEnvelope B C (x - h) := by
    apply obstacleEnvelope_le h0
    intro f hf
    linarith [hright f hf]
  linarith

end KahlerExtension
