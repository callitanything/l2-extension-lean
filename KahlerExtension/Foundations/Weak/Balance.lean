module

public import KahlerExtension.Foundations.Weak.Limit

/-!
# Passing to the weak equation

The two summands in the integral identity in Lemma 3.1(b) of the manuscript
have different limiting arguments. Integrability of the sum and the
principal term suffices for measurability of the error term.
-/

public section

open MeasureTheory Filter Topology

namespace KahlerExtension

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}
  {F H : E → ℂ} {w : E → ℝ} {d : ℝ → E → ℂ} {χ : ℝ → E → ℝ}

/-- Let `F`, `‖H‖²` and `w` be integrable. For `R > 0` let `χ R` be measurable functions bounded
by one in absolute value that converge to `1` almost everywhere as `R` tends to infinity, and let
`(R ‖d R‖)² ≤ w` almost everywhere. If `χ R * F + H * d R` is integrable with integral zero for
every `R > 0`, then the integral of `F` is zero. -/
theorem integral_zero_of_cutoff_identity
    (hF : Integrable F μ) (hH : Integrable (fun x => ‖H x‖ ^ 2) μ) (hw : Integrable w μ)
    (hχ : ∀ R, 0 < R → AEStronglyMeasurable (χ R) μ)
    (hb : ∀ R, 0 < R → ∀ᵐ x ∂μ, |χ R x| ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun R => χ R x) atTop (𝓝 1))
    (hd : ∀ R, 0 < R → ∀ᵐ x ∂μ, (R * ‖d R x‖) ^ 2 ≤ w x)
    (hzero : ∀ R, 0 < R →
      Integrable (fun x => (χ R x : ℂ) * F x + H x * d R x) μ ∧
      (∫ x, (χ R x : ℂ) * F x + H x * d R x ∂μ) = 0) :
    (∫ x, F x ∂μ) = 0 := by
  have hp (R : ℝ) (hR : 0 < R) : Integrable (fun x => (χ R x : ℂ) * F x) μ := by
    apply hF.norm.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable (hχ R hR)).mul hF.aestronglyMeasurable)
    filter_upwards [hb R hR] with x hx
    change ‖(χ R x : ℂ) * F x‖ ≤ ‖F x‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [norm_nonneg (F x)]
  have hm (R : ℝ) (hR : 0 < R) : AEStronglyMeasurable (fun x => H x * d R x) μ := by
    have he := (hzero R hR).1.sub (hp R hR)
    have heq : (fun x => (χ R x : ℂ) * F x + H x * d R x - (χ R x : ℂ) * F x) =
        (fun x => H x * d R x) := by
      funext x
      ring
    change Integrable (fun x => (χ R x : ℂ) * F x + H x * d R x - (χ R x : ℂ) * F x) μ at he
    rw [heq] at he
    exact he.aestronglyMeasurable
  have ha := tendsto_integral_cutoff_mul hF hχ hb hlim
  have he := tendsto_integral_scaled_product hH hw hm hd
  have ht : Tendsto (fun R => (∫ x, (χ R x : ℂ) * F x ∂μ) +
      ∫ x, H x * d R x ∂μ) atTop (𝓝 ((∫ x, F x ∂μ) + 0)) := ha.add he
  have hz : ∀ᶠ R : ℝ in atTop, (∫ x, (χ R x : ℂ) * F x ∂μ) +
      ∫ x, H x * d R x ∂μ = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [← integral_add (hp R hR) (integrable_scaled_product hR hH hw (hm R hR) (hd R hR))]
    exact (hzero R hR).2
  have ht0 : Tendsto (fun R => (∫ x, (χ R x : ℂ) * F x ∂μ) +
      ∫ x, H x * d R x ∂μ) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with R hR
    exact hR.symm
  simpa using tendsto_nhds_unique ht ht0

end KahlerExtension
