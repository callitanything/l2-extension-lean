module

public import KahlerExtension.Foundations.Obstacle.GradientEstimate

/-!
# Gradient distance at a prescribed scale

The quadratic approximation error and uniform error of order
two give a first order estimate for the gradients in Lemma 2.2.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {g f : E → ℝ} {d : ℝ}

/-- If the derivatives of `f` and `g` are Lipschitz with constant `K` and `|f - g| ≤ K d²`
everywhere for some `d > 0`, then the derivatives differ by at most `4 K d` in norm at every
point. -/
theorem gradient_distance {K : NNReal}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hL : LipschitzWith K (fderiv ℝ f)) (hL' : LipschitzWith K (fderiv ℝ g))
    (hd : 0 < d) (he : ∀ z, |f z - g z| ≤ (K : ℝ) * d ^ 2) (x : E) :
    ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ 4 * (K : ℝ) * d := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have hfv := remainder_of_lipschitz_gradient hf hL x (d • v)
  have hgv := remainder_of_lipschitz_gradient hg hL' x (d • v)
  have h0 := he x
  have h1 := he (x + d • v)
  have hnorm : ‖d • v‖ = d := by simp [norm_smul, Real.norm_eq_abs, abs_of_pos hd, hv]
  rw [hnorm] at hfv hgv
  rw [abs_le] at hfv hgv h0 h1
  simp only [map_smul, smul_eq_mul] at hfv hgv
  change |fderiv ℝ f x v - fderiv ℝ g x v| ≤ 4 * (K : ℝ) * d
  rw [abs_le]
  constructor <;> nlinarith

end KahlerExtension
