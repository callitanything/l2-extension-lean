module

public import KahlerExtension.Foundations.Weak.Balance
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Pairing a fixed square-integrable function with a vanishing sequence -/

public section
noncomputable section

open Complex Set MeasureTheory Filter Topology
open scoped ENNReal

namespace OTConverse

/-- If the squared norm integrals of a sequence tend to zero, its pairing with a fixed
square-integrable function tends to zero. -/
theorem integral_product_tendsto_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {H : X → ℂ} {d : ℕ → X → ℂ} (hHm : AEStronglyMeasurable H μ)
    (hH : Integrable (fun x => ‖H x‖ ^ 2) μ)
    (hdm : ∀ n, AEStronglyMeasurable (d n) μ)
    (hd : ∀ n, Integrable (fun x => ‖d n x‖ ^ 2) μ)
    (hlim : Tendsto (fun n => ∫ x, ‖d n x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, H x * d n x ∂μ) atTop (𝓝 0) := by
  have hH2 : MemLp H 2 μ := (memLp_two_iff_integrable_sq_norm hHm).mpr hH
  have hd2 (n : ℕ) : MemLp (d n) 2 μ := (memLp_two_iff_integrable_sq_norm (hdm n)).mpr (hd n)
  have hbound (n : ℕ) : ‖∫ x, H x * d n x ∂μ‖ ≤
      Real.sqrt (∫ x, ‖H x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖d n x‖ ^ 2 ∂μ) := by
    calc
      _ ≤ ∫ x, ‖H x‖ * ‖d n x‖ ∂μ := by simpa only [norm_mul] using norm_integral_le_integral_norm (fun x => H x * d n x)
      _ ≤ _ := by
        have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := H) (g := d n)
          Real.HolderConjugate.two_two (by simpa using hH2) (by simpa using hd2 n)
        simpa only [Real.rpow_ofNat, Real.sqrt_eq_rpow] using h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall hbound)
  simpa using (Real.continuous_sqrt.tendsto 0).comp hlim |>.const_mul (Real.sqrt (∫ x, ‖H x‖ ^ 2 ∂μ))


/-- A fixed real square-integrable function paired with functions converging to zero in square
integral has integrals converging to zero. -/
theorem real_integral_product_tendsto_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {H : X → ℝ} {d : ℕ → X → ℝ} (hHm : AEStronglyMeasurable H μ)
    (hH : Integrable (fun x => ‖H x‖ ^ 2) μ)
    (hdm : ∀ n, AEStronglyMeasurable (d n) μ)
    (hd : ∀ n, Integrable (fun x => ‖d n x‖ ^ 2) μ)
    (hlim : Tendsto (fun n => ∫ x, ‖d n x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, H x * d n x ∂μ) atTop (𝓝 0) := by
  have hH2 : MemLp H 2 μ := (memLp_two_iff_integrable_sq_norm hHm).mpr hH
  have hd2 (n : ℕ) : MemLp (d n) 2 μ := (memLp_two_iff_integrable_sq_norm (hdm n)).mpr (hd n)
  have hbound (n : ℕ) : ‖∫ x, H x * d n x ∂μ‖ ≤
      Real.sqrt (∫ x, ‖H x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖d n x‖ ^ 2 ∂μ) := by
    calc
      _ ≤ ∫ x, ‖H x‖ * ‖d n x‖ ∂μ := by simpa only [norm_mul] using norm_integral_le_integral_norm (fun x => H x * d n x)
      _ ≤ _ := by
        have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := H) (g := d n)
          Real.HolderConjugate.two_two (by simpa using hH2) (by simpa using hd2 n)
        simpa only [Real.rpow_ofNat, Real.sqrt_eq_rpow] using h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall hbound)
  simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
    ((Real.continuous_sqrt.tendsto 0).comp hlim).const_mul (Real.sqrt (∫ x, ‖H x‖ ^ 2 ∂μ))

end OTConverse
