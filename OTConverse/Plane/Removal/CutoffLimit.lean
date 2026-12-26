module

public import OTConverse.Plane.Removal.Cutoff
public import OTConverse.Plane.Removal.WeightedLimit

/-! # Deficit and variation of small-energy cutoffs -/

public section
noncomputable section

open Complex Set MeasureTheory Filter Topology
open scoped ContDiff
open KahlerExtension

namespace OTConverse

/-- Bounded cutoffs converging to one almost everywhere with vanishing weighted Dirichlet energy
have vanishing weighted deficit and first-order variation. -/
theorem cutoff_deficit_variation_tendsto_zero {φ : ℕ → ℂ → ℝ} {θ : ℂ → ℝ}
    (hφ : ∀ n, ContDiff ℝ 2 (φ n)) (hφb : ∀ n z, φ n z ∈ Icc (0 : ℝ) 1)
    (hθ : Continuous θ) (hc : HasCompactSupport θ) (hθ0 : ∀ z, 0 ≤ θ z)
    (hφlim : ∀ᵐ z ∂complexVolume ℂ, z ∈ tsupport θ → Tendsto (fun n => φ n z) atTop (𝓝 1))
    (henergy : Tendsto (fun n => ∫ z, θ z * ((fderiv ℝ (φ n) z (1 : ℂ)) ^ 2 +
      (fderiv ℝ (φ n) z (Complex.I • (1 : ℂ))) ^ 2) ∂complexVolume ℂ) atTop (𝓝 0))
    (C : ℝ) :
    Tendsto (fun n => ∫ z, θ z * ((1 - φ n z) + C *
      (|fderiv ℝ (φ n) z (1 : ℂ)| + |fderiv ℝ (φ n) z (Complex.I • (1 : ℂ))|))
      ∂complexVolume ℂ) atTop (𝓝 0) := by
  let X : ℕ → ℂ → ℝ := fun n z => fderiv ℝ (φ n) z 1
  let Y : ℕ → ℂ → ℝ := fun n z => fderiv ℝ (φ n) z (Complex.I • (1 : ℂ))
  have hX (n : ℕ) : Continuous (X n) :=
    ((hφ n).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hY (n : ℕ) : Continuous (Y n) :=
    ((hφ n).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hsqint (n : ℕ) (q : ℂ → ℝ) (hq : Continuous q) :
      Integrable (fun z => θ z * q z ^ 2) (complexVolume ℂ) :=
    (hθ.mul (hq.pow 2)).integrable_of_hasCompactSupport hc.mul_right
  have henint (n : ℕ) : Integrable (fun z => θ z * ((X n z) ^ 2 + (Y n z) ^ 2))
      (complexVolume ℂ) :=
    (hθ.mul (((hX n).pow 2).add ((hY n).pow 2))).integrable_of_hasCompactSupport hc.mul_right
  have hsq_lim : ∀ q ∈ ({X, Y} : Set (ℕ → ℂ → ℝ)),
      Tendsto (fun n => ∫ z, θ z * (q n z) ^ 2 ∂complexVolume ℂ) atTop (𝓝 0) := by
    intro q hq
    have hqeq : q = X ∨ q = Y := by simpa using hq
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds henergy
    · intro n
      exact integral_nonneg fun z => mul_nonneg (hθ0 z) (sq_nonneg _)
    · intro n
      have hqi : Continuous (q n) := by
        rcases hqeq with rfl | rfl
        · exact hX n
        · exact hY n
      apply integral_mono (hsqint n _ hqi) (henint n)
      intro z
      rcases hqeq with rfl | rfl <;>
        dsimp only [X, Y] at * <;>
        nlinarith [mul_nonneg (hθ0 z) (sq_nonneg (fderiv ℝ (φ n) z (1 : ℂ))),
          mul_nonneg (hθ0 z) (sq_nonneg (fderiv ℝ (φ n) z (Complex.I • (1 : ℂ))))]
  have hxl := weighted_abs_integral_tendsto_zero hθ hc hθ0 hX (hsq_lim X (by simp))
  have hyl := weighted_abs_integral_tendsto_zero hθ hc hθ0 hY (hsq_lim Y (by simp))
  have hθi : Integrable θ (complexVolume ℂ) := hθ.integrable_of_hasCompactSupport hc
  have hdef : Tendsto (fun n => ∫ z, θ z * (1 - φ n z) ∂complexVolume ℂ) atTop (𝓝 0) := by
    have hh := tendsto_integral_of_dominated_convergence θ
      (fun n => (hθ.mul (continuous_const.sub (hφ n).continuous)).aestronglyMeasurable)
      hθi
      (fun n => Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]
        change |θ z * (1 - φ n z)| ≤ θ z
        rw [abs_of_nonneg (mul_nonneg (hθ0 z) (sub_nonneg.mpr (hφb n z).2))]
        nlinarith [(hφb n z).1, hθ0 z])
      (show ∀ᵐ z ∂complexVolume ℂ, Tendsto (fun n => θ z * (1 - φ n z)) atTop (𝓝 0) from by
        filter_upwards [hφlim] with z hz
        by_cases hzS : z ∈ tsupport θ
        · simpa using (tendsto_const_nhds (x := θ z)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hz hzS))
        · simp [image_eq_zero_of_notMem_tsupport hzS])
    simpa using hh
  have hdi (n : ℕ) : Integrable (fun z => θ z * (1 - φ n z)) (complexVolume ℂ) :=
    (hθ.mul (continuous_const.sub (hφ n).continuous)).integrable_of_hasCompactSupport hc.mul_right
  have hxint (n : ℕ) : Integrable (fun z => θ z * |X n z|) (complexVolume ℂ) :=
    (hθ.mul (hX n).abs).integrable_of_hasCompactSupport hc.mul_right
  have hyint (n : ℕ) : Integrable (fun z => θ z * |Y n z|) (complexVolume ℂ) :=
    (hθ.mul (hY n).abs).integrable_of_hasCompactSupport hc.mul_right
  have hsum := hdef.add ((hxl.add hyl).const_mul C)
  convert hsum using 1
  funext n
  rw [← integral_add (hxint n) (hyint n), ← integral_const_mul]
  have hvi : Integrable (fun z => C * (θ z * |X n z| + θ z * |Y n z|)) (complexVolume ℂ) := by
    convert ((hxint n).add (hyint n)).const_mul C using 1
  rw [← integral_add (hdi n) hvi]
  congr 1
  funext z
  dsimp [X, Y]
  ring
  simp

end OTConverse
