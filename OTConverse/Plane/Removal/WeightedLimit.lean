module

public import OTConverse.Plane.Removal.Pairing
public import KahlerExtension.Foundations.AffineSection.Volume

/-! # Weighted Dirichlet energy controls first-order integrals -/

public section
noncomputable section

open Complex Set MeasureTheory Filter Topology
open KahlerExtension

namespace OTConverse

/-- Vanishing weighted square integrals imply vanishing weighted absolute integrals on the support
of a nonnegative compactly supported weight. -/
theorem weighted_abs_integral_tendsto_zero {θ : ℂ → ℝ} {q : ℕ → ℂ → ℝ}
    (hθ : Continuous θ) (hc : HasCompactSupport θ) (hθ0 : ∀ z, 0 ≤ θ z)
    (hq : ∀ n, Continuous (q n))
    (hlim : Tendsto (fun n => ∫ z, θ z * (q n z) ^ 2 ∂complexVolume ℂ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, θ z * |q n z| ∂complexVolume ℂ) atTop (𝓝 0) := by
  let H : ℂ → ℝ := fun z => Real.sqrt (θ z)
  let d : ℕ → ℂ → ℝ := fun n z => H z * |q n z|
  have hH : Continuous H := Real.continuous_sqrt.comp hθ
  have hθi : Integrable θ (complexVolume ℂ) := hθ.integrable_of_hasCompactSupport hc
  have hHsq : (fun z => ‖H z‖ ^ 2) = θ := by
    funext z
    simp [H, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hθ0 z)]
  have hdi (n : ℕ) : Integrable (fun z => ‖d n z‖ ^ 2) (complexVolume ℂ) := by
    have heq : (fun z => ‖d n z‖ ^ 2) = fun z => θ z * (q n z) ^ 2 := by
      funext z
      simp [d, H, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (hθ0 z)]
    rw [heq]
    exact (hθ.mul ((hq n).pow 2)).integrable_of_hasCompactSupport hc.mul_right
  have hdlim : Tendsto (fun n => ∫ z, ‖d n z‖ ^ 2 ∂complexVolume ℂ) atTop (𝓝 0) := by
    convert hlim using 1
    funext n
    congr 1
    funext z
    simp [d, H, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (hθ0 z)]
  have hout := real_integral_product_tendsto_zero hH.aestronglyMeasurable
    (hHsq ▸ hθi) (fun n => (hH.mul (hq n).abs).aestronglyMeasurable) hdi hdlim
  convert hout using 1
  funext n
  congr 1
  funext z
  dsimp [H, d]
  rw [← mul_assoc, Real.mul_self_sqrt (hθ0 z)]

end OTConverse
