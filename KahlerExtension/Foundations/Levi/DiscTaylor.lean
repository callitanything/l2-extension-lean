module

public import KahlerExtension.Foundations.Levi.Taylor
public import KahlerExtension.Foundations.Levi.HessianMean
public import KahlerExtension.Foundations.Plurisubharmonic.Shift

/-!
# Averaging the uniform Taylor bound

For the smooth part of a local potential in Lemma 7.1 the mean
increment over a small circle has Levi form as its quadratic term.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : E → ℝ} {x : E}

/-- If f is twice continuously differentiable at `x`, then its mean over the circle of vectors
`x + aw`, |a| = 1, equals f(x) plus the Levi form of f at `x` in the direction `w`, with an error of
at most ε ‖w‖² for all sufficiently small `w`. The bound on `w` does not depend on its direction. -/
theorem circleShift_taylor (hf : ContDiffAt ℝ 2 f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : E, ‖w‖ < δ →
      |circleShift f w x - f x - leviValue f x w| ≤ ε * ‖w‖ ^ 2 := by
  obtain ⟨δ, hδ, ht⟩ := taylor_second_bound hf hε
  have hnear : ∀ᶠ y in 𝓝 x, ContinuousAt f y := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact hy.continuousAt
  obtain ⟨d, hd, hdb⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min δ d, lt_min hδ hd, ?_⟩
  intro w hw
  have hwδ : ‖w‖ < δ := lt_of_lt_of_le hw (min_le_left _ _)
  have hwd : ‖w‖ < d := lt_of_lt_of_le hw (min_le_right _ _)
  let h : Circle → E := fun a => (a : ℂ) • w
  have hh : Continuous h := continuous_subtypeVal.smul continuous_const
  have hn (a : Circle) : ‖h a‖ = ‖w‖ := by simp [h, norm_smul]
  have hfun : Continuous (fun a : Circle => f (x + h a)) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    apply (hdb ?_).comp (continuous_const.add hh).continuousAt
    change dist (x + h a) x < d
    rw [dist_eq_norm, add_sub_cancel_left, hn]
    exact hwd
  have hlin : Continuous (fun a : Circle => fderiv ℝ f x (h a)) := (fderiv ℝ f x).continuous.comp hh
  have hquad : Continuous (fun a : Circle => secondReal f x (h a) / 2) := by
    dsimp [secondReal]
    fun_prop
  have hiF := hfun.integrable_of_hasCompactSupport (μ := circleLaw) (HasCompactSupport.of_compactSpace _)
  have hiL := hlin.integrable_of_hasCompactSupport (μ := circleLaw) (HasCompactSupport.of_compactSpace _)
  have hiQ := hquad.integrable_of_hasCompactSupport (μ := circleLaw) (HasCompactSupport.of_compactSpace _)
  have hbound : ‖∫ a : Circle, (f (x + h a) - f x - fderiv ℝ f x (h a) -
      secondReal f x (h a) / 2) ∂circleLaw‖ ≤ ε * ‖w‖ ^ 2 := by
    have hh' := norm_integral_le_of_norm_le_const (μ := circleLaw)
      (f := fun a : Circle => f (x + h a) - f x - fderiv ℝ f x (h a) - secondReal f x (h a) / 2)
      (C := ε * ‖w‖ ^ 2) (Filter.Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, ← hn a]
        exact ht _ (by rw [hn]; exact hwδ))
    simpa using hh'
  have heq : (∫ a : Circle, f (x + h a) - f x - fderiv ℝ f x (h a) -
      secondReal f x (h a) / 2 ∂circleLaw) = circleShift f w x - f x - leviValue f x w := by
    have h1 := integral_sub ((hiF.sub (integrable_const (f x))).sub hiL) hiQ
    have h2 := integral_sub (hiF.sub (integrable_const (f x))) hiL
    have h3 := integral_sub hiF (integrable_const (f x))
    change (∫ a : Circle, f (x + h a) - f x - fderiv ℝ f x (h a) - secondReal f x (h a) / 2 ∂circleLaw) =
      (∫ a : Circle, f (x + h a) - f x - fderiv ℝ f x (h a) ∂circleLaw) -
      ∫ a : Circle, secondReal f x (h a) / 2 ∂circleLaw at h1
    change (∫ a : Circle, f (x + h a) - f x - fderiv ℝ f x (h a) ∂circleLaw) =
      (∫ a : Circle, f (x + h a) - f x ∂circleLaw) - ∫ a : Circle, fderiv ℝ f x (h a) ∂circleLaw at h2
    change (∫ a : Circle, f (x + h a) - f x ∂circleLaw) =
      (∫ a : Circle, f (x + h a) ∂circleLaw) - ∫ _ : Circle, f x ∂circleLaw at h3
    rw [h1, h2, h3]
    simp [h, circleShift, circle_linear_integral, circle_second_integral]
  rw [heq, Real.norm_eq_abs] at hbound
  simpa using hbound

/-- The increment of the circular mean of f at `x` over the circle of the vectors a t `v` with
|a| = 1, divided by t², tends to the Levi form of f at `x` in the direction `v` as t → 0+. The
radius of this circle in `E` is t ‖v‖. -/
theorem tendsto_circleShift_levi (hf : ContDiffAt ℝ 2 f x) (v : E) :
    Tendsto (fun t : ℝ => (circleShift f (t • v) x - f x) / t ^ 2)
      (𝓝[>] 0) (𝓝 (leviValue f x v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / (‖v‖ ^ 2 + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, hδ, hb⟩ := circleShift_taylor hf hη
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t • v‖ < δ := by
    have hc : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 (0 : E)) := by
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    filter_upwards [ht (Metric.ball_mem_nhds (0 : E) hδ)] with t ht
    change t • v ∈ ball (0 : E) δ at ht
    simpa only [mem_ball_zero_iff] using ht
  filter_upwards [hsmall, self_mem_nhdsWithin] with t ht htpos
  have htpos : 0 < t := htpos
  have h := hb (t • v) ht
  rw [leviValue_real_smul] at h
  have hnorm : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos, mul_pow]
  rw [hnorm] at h
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos htpos
  have hq : |(circleShift f (t • v) x - f x) / t ^ 2 - leviValue f x v| ≤ η * ‖v‖ ^ 2 := by
    rw [show (circleShift f (t • v) x - f x) / t ^ 2 - leviValue f x v =
      (circleShift f (t • v) x - f x - t ^ 2 * leviValue f x v) / t ^ 2 by field_simp]
    rw [abs_div, abs_of_pos ht2, div_le_iff₀ ht2]
    convert h using 1; field_simp
  rw [Real.dist_eq]
  apply lt_of_le_of_lt hq
  dsimp [η]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < ‖v‖ ^ 2 + 1)]
  nlinarith [sq_nonneg ‖v‖]

end KahlerExtension
