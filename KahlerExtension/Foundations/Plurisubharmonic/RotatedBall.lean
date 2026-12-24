module

public import KahlerExtension.Foundations.Plurisubharmonic.Circle
public import KahlerExtension.Foundations.Weak.Rotation
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# From circular upper bounds to a ball integral

For Lemma 7.1 integrate the circular inequality in the direction
variable. Only the center must have finite deficit. The measure need
not be normalized on the ambient vector space.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- For each `a` in the unit circle, the integral of `V (x + a w)` over `w` in the ball of radius
`r` about the origin equals the integral of `V` over `ball x r`. -/
theorem lintegral_ball_rotate (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) (r : ℝ)
    (V : E → ℝ≥0∞) (a : Circle) :
    (∫⁻ w in ball (0 : E) r, V (x + (a : ℂ) • w) ∂μ) =
      ∫⁻ z in ball x r, V z ∂μ := by
  have ha : ‖(a : ℂ)‖ = 1 := Circle.norm_coe a
  obtain ⟨hrot, hrotEmb⟩ := unit_rotation μ ha
  let φ : E → E := fun w => x + (a : ℂ) • w
  have hp : MeasurePreserving φ μ μ := (measurePreserving_add_left μ x).comp hrot
  have hemb : MeasurableEmbedding φ :=
    (Homeomorph.addLeft x).measurableEmbedding.comp hrotEmb
  have hpre : φ ⁻¹' ball x r = ball (0 : E) r := by
    ext y
    simp [φ, mem_ball, dist_eq_norm, norm_smul, ha]
  have h := (hp.restrict_preimage_emb hemb (ball x r)).lintegral_comp_emb hemb V
  rw [hpre] at h
  exact h

/-- Let `V` be a measurable function with values in `[0, ∞]`. If its mean over the circle with
center `x` and radius vector `w` is at most `V x` for all `‖w‖ < r`, then its integral over
`ball x r` is at most `V x` times the measure of a ball of radius `r`. -/
theorem lintegral_ball_le_of_circle {x : E} {r : ℝ} {V : E → ℝ≥0∞}
    (hV : Measurable V)
    (hmean : ∀ w ∈ ball (0 : E) r, (∫⁻ a : Circle, V (x + (a : ℂ) • w) ∂circleLaw) ≤ V x) :
    (∫⁻ z in ball x r, V z ∂μ) ≤ V x * μ (ball (0 : E) r) := by
  have hmeas : Measurable (fun p : E × Circle => V (x + (p.2 : ℂ) • p.1)) := by
    apply hV.comp
    fun_prop
  have hswap := lintegral_lintegral_swap (μ := μ.restrict (ball (0 : E) r))
    (ν := circleLaw) (f := fun w a => V (x + (a : ℂ) • w)) hmeas.aemeasurable
  have hbound : (∫⁻ w in ball (0 : E) r, ∫⁻ a : Circle,
      V (x + (a : ℂ) • w) ∂circleLaw ∂μ) ≤
      V x * μ (ball (0 : E) r) := by
    calc
      _ ≤ ∫⁻ _ in ball (0 : E) r, V x ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
        exact hmean w hw
      _ = _ := by simp [lintegral_const]
  rw [hswap] at hbound
  have heq : (∫⁻ a : Circle, ∫⁻ w in ball (0 : E) r,
      V (x + (a : ℂ) • w) ∂μ ∂circleLaw) =
      ∫⁻ z in ball x r, V z ∂μ := by
    simp_rw [lintegral_ball_rotate μ x r V]
    simp
  rwa [heq] at hbound

end KahlerExtension
