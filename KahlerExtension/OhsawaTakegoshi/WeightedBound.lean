module

public import KahlerExtension.Foundations.Plurisubharmonic.BallMean
public import KahlerExtension.Foundations.Plurisubharmonic.TruncateWeight

/-!
# Uniform pointwise bounds from a weighted integral

For the limiting argument of Remark 2.4, the mass of a fixed ball is
positive and its center can move in a smaller ball.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {D : Set E} {F : ℕ → E → ℂ} {w : ℕ → E → EReal}
  {x : E} {r M : ℝ} {A : ℝ≥0∞}

/-- Let Fₙ be holomorphic on D, which contains the ball of radius 2r about x, and let the weights
wₙ be at most a real number M on that ball. If the weighted integrals over D are bounded by one
finite A, then the Fₙ are uniformly bounded on the ball of radius r about x. -/
theorem norm_bound_of_weightedIntegral (hr : 0 < r) (hsub : ball x (2 * r) ⊆ D)
    (hf : ∀ n, DifferentiableOn ℂ (F n) D)
    (hw : ∀ n, ∀ z ∈ ball x (2 * r), w n z ≤ M)
    (hA : A < ∞) (hb : ∀ n, weightedIntegral μ D (F n) (w n) ≤ A) :
    ∃ C : ℝ, ∀ n, ∀ z ∈ ball x r, ‖F n z‖ ≤ C := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let m := μ (ball (0 : E) r)
  let T := EReal.exp (M : EReal) * A / m
  have hm0 : m ≠ 0 := (measure_ball_pos μ (0 : E) hr).ne'
  have hmfin : m ≠ ∞ := measure_ball_ne_top
  have hT : T ≠ ∞ := ENNReal.div_ne_top (ENNReal.mul_ne_top (by simp) hA.ne) hm0
  refine ⟨T.toReal + 1, ?_⟩
  intro n z hz
  have hball : ball z r ⊆ ball x (2 * r) := by
    intro y hy
    have ht := dist_triangle y z x
    change dist y x < 2 * r
    change dist y z < r at hy
    change dist z x < r at hz
    linarith
  have hmass := norm_sq_mul_ball_le (μ := μ) (hf n) (hball.trans hsub)
  have hweight := unweighted_le_of_le (μ := μ) (f := F n) (φ := w n)
    (c := M) measurableSet_ball (fun y hy => hw n y (hball hy))
  have hmono := weightedIntegral_mono_set (μ := μ) (f := F n) (φ := w n) (hball.trans hsub)
  have hprod : ENNReal.ofReal (‖F n z‖ ^ 2) * m ≤ EReal.exp (M : EReal) * A :=
    hmass.trans (hweight.trans ((mul_le_mul_right hmono _).trans (mul_le_mul_right (hb n) _)))
  have hq : ENNReal.ofReal (‖F n z‖ ^ 2) ≤ T :=
    (ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl hmfin)).2 hprod
  have hreal := ENNReal.toReal_mono hT hq
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hreal
  nlinarith [sq_nonneg (‖F n z‖ - 1), norm_nonneg (F n z)]

end KahlerExtension
