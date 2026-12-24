module

public import KahlerExtension.Foundations.Levi.TaylorNear
public import KahlerExtension.Foundations.Levi.DiscTaylor

/-!
# A local submean inequality for a positive Laplacian

For Lemma 3.4(b) a positive Laplacian at a point gives a submean inequality
for nearby centers and small radii with a common bound.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

namespace KahlerExtension

variable {f : ℂ → ℝ} {x : ℂ}

/-- Let f be twice continuously differentiable on ℂ with positive Levi form at `x`. For all centers
near `x` and all sufficiently small radii, with one neighborhood for both, the value of f at the
center is at most its mean over the circle. The hypothesis is strict, the conclusion is not. -/
theorem eventually_submean_of_leviValue_pos (hf : ContDiff ℝ 2 f) (hx : 0 < leviValue f x 1) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (x, 0), f p.1 ≤ circleShift f p.2 p.1 := by
  obtain ⟨δ, hδ, ht⟩ := taylor_near hf x hx
  filter_upwards [Metric.ball_mem_nhds (x, (0 : ℂ)) hδ] with p hp
  have hp' : p.1 ∈ ball x δ ∧ ‖p.2‖ < δ := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hp
    exact ⟨hp.1, by simpa [dist_zero_right] using hp.2⟩
  let y := p.1
  let w := p.2
  have hy : y ∈ ball x δ := hp'.1
  have hw : ‖w‖ < δ := hp'.2
  let h : Circle → ℂ := fun a => (a : ℂ) • w
  have hh : Continuous h := continuous_subtypeVal.smul continuous_const
  have hn (a : Circle) : ‖h a‖ = ‖w‖ := by simp [h]
  have hfun : Continuous (fun a : Circle => f (y + h a)) :=
    hf.continuous.comp (continuous_const.add hh)
  have hlin : Continuous (fun a : Circle => fderiv ℝ f y (h a)) := (fderiv ℝ f y).continuous.comp hh
  have hquad : Continuous (fun a : Circle => secondReal f x (h a) / 2) := by
    dsimp [secondReal]
    fun_prop
  have hiF := hfun.integrable_of_hasCompactSupport (μ := circleLaw) (HasCompactSupport.of_compactSpace _)
  have hiL := hlin.integrable_of_hasCompactSupport (μ := circleLaw) (HasCompactSupport.of_compactSpace _)
  have hiQ := hquad.integrable_of_hasCompactSupport (μ := circleLaw) (HasCompactSupport.of_compactSpace _)
  have hbound : ‖∫ a : Circle, (f (y + h a) - f y - fderiv ℝ f y (h a) -
      secondReal f x (h a) / 2) ∂circleLaw‖ ≤ leviValue f x 1 * ‖w‖ ^ 2 := by
    have hh' := norm_integral_le_of_norm_le_const (μ := circleLaw)
      (f := fun a : Circle => f (y + h a) - f y - fderiv ℝ f y (h a) - secondReal f x (h a) / 2)
      (C := leviValue f x 1 * ‖w‖ ^ 2) (Filter.Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, ← hn a]
        exact ht y hy _ (by rw [hn]; exact hw))
    simpa using hh'
  have heq : (∫ a : Circle, f (y + h a) - f y - fderiv ℝ f y (h a) -
      secondReal f x (h a) / 2 ∂circleLaw) = circleShift f w y - f y - leviValue f x w := by
    have h1 := integral_sub ((hiF.sub (integrable_const (f y))).sub hiL) hiQ
    have h2 := integral_sub (hiF.sub (integrable_const (f y))) hiL
    have h3 := integral_sub hiF (integrable_const (f y))
    change (∫ a : Circle, f (y + h a) - f y - fderiv ℝ f y (h a) - secondReal f x (h a) / 2 ∂circleLaw) =
      (∫ a : Circle, f (y + h a) - f y - fderiv ℝ f y (h a) ∂circleLaw) -
      ∫ a : Circle, secondReal f x (h a) / 2 ∂circleLaw at h1
    change (∫ a : Circle, f (y + h a) - f y - fderiv ℝ f y (h a) ∂circleLaw) =
      (∫ a : Circle, f (y + h a) - f y ∂circleLaw) - ∫ a : Circle, fderiv ℝ f y (h a) ∂circleLaw at h2
    change (∫ a : Circle, f (y + h a) - f y ∂circleLaw) =
      (∫ a : Circle, f (y + h a) ∂circleLaw) - ∫ _ : Circle, f y ∂circleLaw at h3
    rw [h1, h2, h3]
    have hl : (∫ a : Circle, fderiv ℝ f y (h a) ∂circleLaw) = 0 :=
      circle_linear_integral (fderiv ℝ f y) w
    have hq : (∫ a : Circle, secondReal f x (h a) / 2 ∂circleLaw) = leviValue f x w :=
      circle_second_integral f x w
    rw [hl, hq]
    simp [h, circleShift]
  rw [heq, Real.norm_eq_abs] at hbound
  have hlev : leviValue f x w = ‖w‖ ^ 2 * leviValue f x 1 := by
    simpa [Complex.normSq_eq_norm_sq] using leviValue_smul f x (1 : ℂ) w
  rw [hlev] at hbound
  change f y ≤ circleShift f w y
  have hh := (abs_le.mp hbound).1
  nlinarith


end KahlerExtension
