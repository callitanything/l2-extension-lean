module

public import KahlerExtension.Foundations.Plurisubharmonic.DiscSquare
public import KahlerExtension.Foundations.Plurisubharmonic.RotatedBall

/-!
# Square submean over a ball

Average in the direction variable in the proof of Remark 2.4.
The normalization is the mass of a ball for an arbitrary Haar measure.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {D : Set E} {f : E → ℂ} {x : E} {r : ℝ}

/-- If `f` is holomorphic on a set containing `ball x r`, then `‖f x‖²` times the measure of a
ball of radius `r` is at most the integral of `‖f‖²` over `ball x r`. -/
theorem norm_sq_mul_ball_le (hf : DifferentiableOn ℂ f D) (hx : ball x r ⊆ D) :
    ENNReal.ofReal (‖f x‖ ^ 2) * μ (ball (0 : E) r) ≤
      ∫⁻ z in ball x r, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ := by
  by_cases hr : 0 < r
  · let U := ball x r
    have hcont : ContinuousOn f U := hf.continuousOn.mono hx
    have hm : Measurable (fun z : U => f z) := (continuousOn_iff_continuous_domRestrict.mp hcont).measurable
    obtain ⟨g, hg, hgf⟩ := (MeasurableEmbedding.subtypeVal measurableSet_ball).exists_measurable_extend hm (fun _ => ⟨0⟩)
    let V : E → ℝ≥0∞ := fun z => ENNReal.ofReal (‖g z‖ ^ 2)
    have hV : Measurable V := (hg.norm.pow_const 2).ennreal_ofReal
    have hVeq : ∀ z ∈ U, V z = ENNReal.ofReal (‖f z‖ ^ 2) := by
      intro z hz
      change ENNReal.ofReal (‖g z‖ ^ 2) = _
      have hz' := congrFun hgf ⟨z, hz⟩
      exact congrArg (fun c : ℂ => ENNReal.ofReal (‖c‖ ^ 2)) hz'
    have hmean : ∀ w ∈ ball (0 : E) r,
        ENNReal.ofReal (‖f x‖ ^ 2) ≤ ∫⁻ a : Circle, V (x + (a : ℂ) • w) ∂circleLaw := by
      intro w hw
      have hw' : ‖w‖ < r := by simpa [mem_ball_zero_iff] using hw
      have hdisc : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • w ∈ D := by
        intro a ha
        apply hx
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg w) ha) hw'
      have h := line_norm_sq_lintegral hf x w hdisc
      apply h.trans
      apply le_of_eq
      apply lintegral_congr
      intro a
      have haU : x + (a : ℂ) • w ∈ U := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Circle.norm_coe, one_mul]
        exact hw'
      exact (hVeq _ haU).symm
    have hmeas : Measurable (fun p : E × Circle => V (x + (p.2 : ℂ) • p.1)) := by
      apply hV.comp
      fun_prop
    have hswap := lintegral_lintegral_swap (μ := μ.restrict (ball (0 : E) r))
      (ν := circleLaw) (f := fun w a => V (x + (a : ℂ) • w)) hmeas.aemeasurable
    have hbound : ENNReal.ofReal (‖f x‖ ^ 2) * μ (ball (0 : E) r) ≤
        ∫⁻ w in ball (0 : E) r, ∫⁻ a : Circle, V (x + (a : ℂ) • w) ∂circleLaw ∂μ := by
      calc
        _ = ∫⁻ _ in ball (0 : E) r, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := by simp
        _ ≤ _ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
          exact hmean w hw
    rw [hswap] at hbound
    have heq : (∫⁻ a : Circle, ∫⁻ w in ball (0 : E) r,
        V (x + (a : ℂ) • w) ∂μ ∂circleLaw) = ∫⁻ z in U, V z ∂μ := by
      simp_rw [lintegral_ball_rotate μ x r V]
      simp [U]
    rw [heq] at hbound
    apply hbound.trans_eq
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact hVeq z hz
  · have hr' : r ≤ 0 := le_of_not_gt hr
    simp [ball_eq_empty.mpr hr']

end KahlerExtension
