module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Controlling the boundary term in Lemma 3.1(b) of the manuscript

The measure can be restricted to the part of a test support inside the
domain. The function H absorbs the test function. The square of the scaled
cutoff derivative is bounded by an integrable directional metric density.
No common exceptional set for all radii is required.
-/

public section

open MeasureTheory Filter Topology

namespace KahlerExtension

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}
  {H : E → ℂ} {w : E → ℝ} {d : ℝ → E → ℂ}

/-- If `(R ‖b‖)² ≤ W` with `R > 0`, then `‖a b‖ ≤ R⁻¹ (‖a‖² + W)`. -/
theorem scaled_product_le {a b : ℂ} {R W : ℝ}
    (hR : 0 < R) (hb : (R * ‖b‖) ^ 2 ≤ W) :
    ‖a * b‖ ≤ R⁻¹ * (‖a‖ ^ 2 + W) := by
  rw [norm_mul, ← div_eq_inv_mul, le_div_iff₀ hR]
  nlinarith [sq_nonneg (‖a‖ - R * ‖b‖), mul_nonneg (norm_nonneg a) (mul_nonneg hR.le (norm_nonneg b))]

/-- For a fixed `R > 0`, let `‖H‖²` and `w` be integrable and `(R ‖d R‖)² ≤ w` almost everywhere.
If the product `H * d R` is measurable, then it is integrable. -/
theorem integrable_scaled_product {R : ℝ} (hR : 0 < R)
    (hH : Integrable (fun x => ‖H x‖ ^ 2) μ) (hw : Integrable w μ)
    (hm : AEStronglyMeasurable (fun x => H x * d R x) μ)
    (hd : ∀ᵐ x ∂μ, (R * ‖d R x‖) ^ 2 ≤ w x) :
    Integrable (fun x => H x * d R x) μ := by
  have hi : Integrable (fun x => R⁻¹ * (‖H x‖ ^ 2 + w x)) μ :=
    (hH.add hw).const_mul R⁻¹
  apply hi.mono' hm
  filter_upwards [hd] with x hx
  exact scaled_product_le hR hx

/-- Let `‖H‖²` and `w` be integrable, with `(R ‖d R‖)² ≤ w` almost everywhere for each `R > 0`.
Then the integral of `H * d R` tends to zero as `R` tends to infinity. -/
theorem tendsto_integral_scaled_product
    (hH : Integrable (fun x => ‖H x‖ ^ 2) μ) (hw : Integrable w μ)
    (hm : ∀ R, 0 < R → AEStronglyMeasurable (fun x => H x * d R x) μ)
    (hd : ∀ R, 0 < R → ∀ᵐ x ∂μ, (R * ‖d R x‖) ^ 2 ≤ w x) :
    Tendsto (fun R => ∫ x, H x * d R x ∂μ) atTop (𝓝 0) := by
  have hb : Integrable (fun x => ‖H x‖ ^ 2 + w x) μ := hH.add hw
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun R : ℝ => R⁻¹ * ∫ x, (‖H x‖ ^ 2 + w x) ∂μ) atTop (𝓝 0) from by
      simpa using (tendsto_inv_atTop_zero.mul_const (∫ x, (‖H x‖ ^ 2 + w x) ∂μ)))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hp : Integrable (fun x => H x * d R x) μ :=
    integrable_scaled_product hR hH hw (hm R hR) (hd R hR)
  calc
    ‖∫ x, H x * d R x ∂μ‖ ≤ ∫ x, ‖H x * d R x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, R⁻¹ * (‖H x‖ ^ 2 + w x) ∂μ := by
      apply integral_mono_ae hp.norm (hb.const_mul R⁻¹)
      filter_upwards [hd R hR] with x hx
      exact scaled_product_le hR hx
    _ = R⁻¹ * ∫ x, (‖H x‖ ^ 2 + w x) ∂μ := integral_const_mul _ _

/-- Let `F` be integrable and let `χ R` be measurable functions bounded by one in absolute value
that converge to `1` almost everywhere as `R` tends to infinity. Then the integral of `χ R * F`
tends to the integral of `F`. -/
theorem tendsto_integral_cutoff_mul {χ : ℝ → E → ℝ} {F : E → ℂ}
    (hF : Integrable F μ)
    (hχ : ∀ R, 0 < R → AEStronglyMeasurable (χ R) μ)
    (hb : ∀ R, 0 < R → ∀ᵐ x ∂μ, |χ R x| ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun R => χ R x) atTop (𝓝 1)) :
    Tendsto (fun R => ∫ x, (χ R x : ℂ) * F x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖F x‖)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable (hχ R hR)).mul hF.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    filter_upwards [hb R hR] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [norm_nonneg (F x)]
  · exact hF.norm
  · filter_upwards [hlim] with x hx
    simpa using ((Complex.continuous_ofReal.tendsto 1).comp hx).mul tendsto_const_nhds

end KahlerExtension
