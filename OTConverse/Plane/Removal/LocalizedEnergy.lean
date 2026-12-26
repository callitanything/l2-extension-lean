module

public import OTConverse.Plane.Removal.Cutoff
public import KahlerExtension.Foundations.Weak.Weyl

/-! # Localizing the energy of a planar cutoff -/

public section
noncomputable section

open Complex Set MeasureTheory Filter Topology
open scoped ContDiff
open KahlerExtension

namespace OTConverse

/-- On a measurable set where a nonnegative compactly supported weight equals one, vanishing
weighted Dirichlet energy implies vanishing square norm of the conjugate derivative. -/
theorem localized_barD_energy {φ : ℕ → ℂ → ℝ} {η : ℂ → ℝ} {K T : Set ℂ}
    (hφ : ∀ n, ContDiff ℝ 2 (φ n)) (hη : ContDiff ℝ 2 η)
    (hc : HasCompactSupport η) (hη0 : ∀ z, 0 ≤ η z) (hK : MeasurableSet K)
    (hηK : ∀ z ∈ K, η z = 1)
    (he : Tendsto (fun n => ∫ z, η z * ((fderiv ℝ (φ n) z (1 : ℂ)) ^ 2 +
      (fderiv ℝ (φ n) z (Complex.I • (1 : ℂ))) ^ 2) ∂complexVolume ℂ) atTop (𝓝 0)) :
    let d : ℕ → ℂ → ℂ := fun n => K.indicator (fun z => barD (fun x => (φ n x : ℂ)) z 1)
    (∀ n, AEStronglyMeasurable (d n) ((complexVolume ℂ).restrict T)) ∧
    (∀ n, Integrable (fun z => ‖d n z‖ ^ 2) ((complexVolume ℂ).restrict T)) ∧
    Tendsto (fun n => ∫ z, ‖d n z‖ ^ 2 ∂(complexVolume ℂ).restrict T) atTop (𝓝 0) := by
  dsimp only
  let d : ℕ → ℂ → ℂ := fun n => K.indicator (fun z => barD (fun x => (φ n x : ℂ)) z 1)
  let e : ℕ → ℂ → ℝ := fun n z => η z * ((fderiv ℝ (φ n) z (1 : ℂ)) ^ 2 +
      (fderiv ℝ (φ n) z (Complex.I • (1 : ℂ))) ^ 2)
  have hdcont (n : ℕ) : Continuous (fun z => barD (fun x => (φ n x : ℂ)) z 1) := by
    have hp : ContDiff ℝ 1 (fun z => (φ n z : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((hφ n).of_le (by norm_num))
    unfold barD
    exact ((hp.continuous_fderiv (by norm_num)).clm_apply continuous_const).add
      (continuous_const.mul ((hp.continuous_fderiv (by norm_num)).clm_apply continuous_const))
  have hdm (n : ℕ) : AEStronglyMeasurable (d n) ((complexVolume ℂ).restrict T) :=
    ((hdcont n).aestronglyMeasurable).indicator hK
  have heint (n : ℕ) : Integrable (e n) (complexVolume ℂ) := by
    have hfd (v : ℂ) : Continuous (fun z => fderiv ℝ (φ n) z v) :=
      ((hφ n).continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (hη.continuous.mul (((hfd 1).pow 2).add ((hfd (Complex.I • (1 : ℂ))).pow 2))).integrable_of_hasCompactSupport hc.mul_right
  have henon (n : ℕ) (z : ℂ) : 0 ≤ e n z :=
    mul_nonneg (hη0 z) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hdle (n : ℕ) (z : ℂ) : ‖d n z‖ ^ 2 ≤ e n z := by
    by_cases hz : z ∈ K
    · simp only [d, indicator_of_mem hz, norm_barD_ofReal_sq ((hφ n).differentiable (by norm_num) z), e, hηK z hz, one_mul]
      exact le_rfl
    · simpa [d, hz] using henon n z
  have hdi (n : ℕ) : Integrable (fun z => ‖d n z‖ ^ 2) ((complexVolume ℂ).restrict T) := by
    apply ((heint n).mono_measure Measure.restrict_le_self).mono' ((hdm n).norm.fun_pow 2)
    filter_upwards with z
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖d n z‖)] using hdle n z
  have hle (n : ℕ) : (∫ z, ‖d n z‖ ^ 2 ∂(complexVolume ℂ).restrict T) ≤ ∫ z, e n z ∂complexVolume ℂ := by
    calc
      _ ≤ ∫ z, e n z ∂(complexVolume ℂ).restrict T :=
        integral_mono (hdi n) ((heint n).mono_measure Measure.restrict_le_self) (hdle n)
      _ ≤ _ := integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall (henon n)) (heint n)
  refine ⟨hdm, hdi, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
  · intro n
    exact integral_nonneg (fun z => sq_nonneg _)
  · exact hle

end OTConverse
