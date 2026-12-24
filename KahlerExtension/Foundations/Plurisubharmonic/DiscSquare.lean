module

public import KahlerExtension.Foundations.Plurisubharmonic.DiscMean
public import KahlerExtension.Foundations.Plurisubharmonic.PSH

/-!
# Squared modulus on a complex line

The mean identity implies a submean bound for the squared modulus.
This gives the plurisubharmonic weight used in Section 5 and the elementary
estimate for families of holomorphic extensions in Lemma 2.3.
-/

public section

noncomputable section

open Set MeasureTheory Metric
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {D : Set E} {f : E → ℂ}

private theorem circle_continuous (hf : DifferentiableOn ℂ f D) (x v : E)
    (hd : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • v ∈ D) :
    Continuous (fun a : Circle => f (x + (a : ℂ) • v)) := by
  have hdisc : DifferentiableOn ℂ (fun z : ℂ => f (x + z • v)) (closedBall 0 1) := by
    apply hf.comp (by fun_prop)
    intro z hz
    exact hd z (by simpa [mem_closedBall, dist_zero_right] using hz)
  have hco : ContinuousOn (fun z : ℂ => f (x + z • v)) (closedBall 0 1) := hdisc.continuousOn
  have hc : ContinuousOn (fun a : Circle => f (x + (a : ℂ) • v)) univ :=
    hco.comp continuous_subtypeVal.continuousOn (fun a _ => by simp [mem_closedBall, dist_zero_right])
  exact continuousOn_univ.mp hc

/-- If `f` is holomorphic on `D` and the closed disc `x + a v`, `‖a‖ ≤ 1`, lies in `D`, then
`‖f x‖²` is at most the mean of `‖f‖²` over the boundary circle of the disc. -/
theorem line_norm_sq_mean (hf : DifferentiableOn ℂ f D) (x v : E)
    (hd : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • v ∈ D) :
    ‖f x‖ ^ 2 ≤ ∫ a : Circle, ‖f (x + (a : ℂ) • v)‖ ^ 2 ∂circleLaw := by
  let g : Circle → ℂ := fun a => f (x + (a : ℂ) • v)
  have hg : Continuous g := circle_continuous hf x v hd
  have hgint : Integrable g circleLaw := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn : Integrable (fun a => ‖g a‖) circleLaw := hgint.norm
  have hs : Integrable (fun a => ‖g a‖ ^ 2) circleLaw :=
    hg.norm.pow 2 |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : (∫ a, g a ∂circleLaw) = f x := line_holomorphic_mean hf x v hd
  have hnorm : ‖f x‖ ≤ ∫ a, ‖g a‖ ∂circleLaw := by
    rw [← hmean]
    exact norm_integral_le_integral_norm g
  have hpoint (a : Circle) : 2 * ‖f x‖ * ‖g a‖ ≤ ‖f x‖ ^ 2 + ‖g a‖ ^ 2 := by
    nlinarith [sq_nonneg (‖f x‖ - ‖g a‖)]
  have hi := integral_mono (hn.const_mul (2 * ‖f x‖)) ((integrable_const _).add hs) hpoint
  change (∫ a, 2 * ‖f x‖ * ‖g a‖ ∂circleLaw) ≤
    ∫ a, ‖f x‖ ^ 2 + ‖g a‖ ^ 2 ∂circleLaw at hi
  rw [integral_const_mul, integral_add (integrable_const _) hs] at hi
  simp [Measure.real] at hi
  change ‖f x‖ ^ 2 ≤ ∫ a, ‖g a‖ ^ 2 ∂circleLaw
  nlinarith [mul_nonneg (norm_nonneg (f x)) (sub_nonneg.mpr hnorm)]

/-- The submean inequality for `‖f‖²` on a closed disc in `D`, for `f` holomorphic on `D`, stated
with the integral of nonnegative extended-real functions. -/
theorem line_norm_sq_lintegral (hf : DifferentiableOn ℂ f D) (x v : E)
    (hd : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • v ∈ D) :
    ENNReal.ofReal (‖f x‖ ^ 2) ≤
      ∫⁻ a : Circle, ENNReal.ofReal (‖f (x + (a : ℂ) • v)‖ ^ 2) ∂circleLaw := by
  have hc := circle_continuous hf x v hd
  have hi : Integrable (fun a : Circle => ‖f (x + (a : ℂ) • v)‖ ^ 2) circleLaw :=
    (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := ENNReal.ofReal_le_ofReal (line_norm_sq_mean hf x v hd)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at h
  exact h

/-- The squared modulus of a holomorphic function on `D` is plurisubharmonic on `D`. -/
theorem isPSHOn_norm_sq (hf : DifferentiableOn ℂ f D) :
    IsPSHOn (fun z => (↑(‖f z‖ ^ 2) : EReal)) D := by
  have hc : ContinuousOn (fun z => (↑(‖f z‖ ^ 2) : EReal)) D :=
    continuous_coe_real_ereal.continuousOn.comp (hf.continuousOn.norm.pow 2) (mapsTo_univ _ _)
  refine ⟨hc.upperSemicontinuousOn, ?_, ?_⟩
  · intro x hx
    change ((‖f x‖ ^ 2 : ℝ) : EReal) < ⊤
    exact EReal.coe_lt_top _
  · intro x v hd M hM
    have hnon (a : Circle) : 0 ≤ M - ‖f (x + (a : ℂ) • v)‖ ^ 2 := by
      apply sub_nonneg.mpr
      have h := hM (a : ℂ) (by simp)
      change ((‖f (x + (a : ℂ) • v)‖ ^ 2 : ℝ) : EReal) ≤ (M : EReal) at h
      exact EReal.coe_le_coe_iff.mp h
    have hcont := circle_continuous hf x v hd
    have hi : Integrable (fun a : Circle => M - ‖f (x + (a : ℂ) • v)‖ ^ 2) circleLaw :=
      (continuous_const.sub (hcont.norm.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmean := line_norm_sq_mean hf x v hd
    have hin : (∫ a : Circle, M - ‖f (x + (a : ℂ) • v)‖ ^ 2 ∂circleLaw) ≤ M - ‖f x‖ ^ 2 := by
      have hiQ : Integrable (fun a : Circle => ‖f (x + (a : ℂ) • v)‖ ^ 2) circleLaw :=
        (hcont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hs := integral_sub (integrable_const M) hiQ
      change (∫ a : Circle, M - ‖f (x + (a : ℂ) • v)‖ ^ 2 ∂circleLaw) =
        (∫ _ : Circle, M ∂circleLaw) - ∫ a : Circle, ‖f (x + (a : ℂ) • v)‖ ^ 2 ∂circleLaw at hs
      rw [hs]
      simp [Measure.real]
      linarith
    have he : (∫⁻ a : Circle, ENNReal.ofReal (M - ‖f (x + (a : ℂ) • v)‖ ^ 2) ∂circleLaw) ≤
        ENNReal.ofReal (M - ‖f x‖ ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnon)]
      exact ENNReal.ofReal_le_ofReal hin
    change (∫⁻ a : Circle, ((M : EReal) - ((‖f (x + (a : ℂ) • v)‖ ^ 2 : ℝ) : EReal)).toENNReal ∂circleLaw) ≤
      ((M : EReal) - ((‖f x‖ ^ 2 : ℝ) : EReal)).toENNReal
    have hval (u : ℝ) : ((M : EReal) - (u : EReal)).toENNReal = ENNReal.ofReal (M - u) := by
      exact EReal.real_coe_toENNReal (M - u)
    simp only [hval]
    exact he

end KahlerExtension
