module

public import OTConverse.Plane.Removal.Energy
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth cutoffs of functions with small Dirichlet energy -/

public section
noncomputable section

open Complex Set MeasureTheory Filter Topology
open scoped ContDiff
open KahlerExtension

namespace OTConverse

/-- A smooth transition preserves the vanishing of local Dirichlet energy for a uniformly bounded
sequence. -/
theorem transition_energy_tendsto_zero {u : ℕ → ℂ → ℝ} {η : ℂ → ℝ}
    (hu : ∀ n, ContDiff ℝ 2 (u n)) (hη : ContDiff ℝ 2 η)
    (hc : HasCompactSupport η) (hη0 : ∀ z, 0 ≤ η z)
    (hb : ∀ n z, z ∈ tsupport η → u n z ∈ Icc (-3 : ℝ) 0)
    (he : Tendsto (fun n => ∫ z, η z * ((fderiv ℝ (u n) z (1 : ℂ)) ^ 2 +
      (fderiv ℝ (u n) z (Complex.I • (1 : ℂ))) ^ 2) ∂complexVolume ℂ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, η z *
      ((fderiv ℝ (fun x => Real.smoothTransition (u n x + 3 / 2)) z (1 : ℂ)) ^ 2 +
       (fderiv ℝ (fun x => Real.smoothTransition (u n x + 3 / 2)) z
        (Complex.I • (1 : ℂ))) ^ 2) ∂complexVolume ℂ) atTop (𝓝 0) := by
  let g : ℕ → ℂ → ℝ := fun n z => Real.smoothTransition (u n z + 3 / 2)
  have hg (n : ℕ) : ContDiff ℝ 2 (g n) :=
    Real.smoothTransition.contDiff.comp ((hu n).add contDiff_const)
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (-3 : ℝ) 3)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff : ContDiff ℝ 2 Real.smoothTransition).continuous_deriv
      (by norm_num)).continuousOn
  let L : ℝ := |C| + 1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hder (n : ℕ) (z v : ℂ) : fderiv ℝ (g n) z v =
      deriv Real.smoothTransition (u n z + 3 / 2) * fderiv ℝ (u n) z v := by
    dsimp [g]
    rw [fderiv_fun_comp z
      ((Real.smoothTransition.contDiff : ContDiff ℝ 2 Real.smoothTransition).differentiable (by norm_num) _)
      (((hu n).add contDiff_const).differentiable (by norm_num) z)]
    simp only [ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, smul_eq_mul]
    have hd : fderiv ℝ (fun x => u n x + 3 / 2) z = fderiv ℝ (u n) z := by
      rw [fderiv_fun_add ((hu n).differentiable (by norm_num) z)
        (differentiableAt_const (3 / 2 : ℝ))]
      simp
    rw [hd]
    ring
  have hbound (n : ℕ) (z : ℂ) (hz : z ∈ tsupport η) :
      |deriv Real.smoothTransition (u n z + 3 / 2)| ≤ L := by
    have hh := hb n z hz
    have hz' : u n z + 3 / 2 ∈ Icc (-3 : ℝ) 3 := by constructor <;> linarith [hh.1, hh.2]
    have hh' := hC _ hz'
    rw [Real.norm_eq_abs] at hh'
    dsimp [L]
    linarith [le_abs_self C]
  have hint (n : ℕ) (f : ℂ → ℝ) (hf : ContDiff ℝ 2 f) :
      Integrable (fun z => η z * ((fderiv ℝ f z (1 : ℂ)) ^ 2 +
      (fderiv ℝ f z (Complex.I • (1 : ℂ))) ^ 2)) (complexVolume ℂ) := by
    have hfd (v : ℂ) : Continuous (fun z => fderiv ℝ f z v) :=
      (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (hη.continuous.mul (((hfd 1).pow 2).add ((hfd (Complex.I • (1 : ℂ))).pow 2))).integrable_of_hasCompactSupport hc.mul_right
  have hup : Tendsto (fun n => L ^ 2 * ∫ z, η z * ((fderiv ℝ (u n) z (1 : ℂ)) ^ 2 +
      (fderiv ℝ (u n) z (Complex.I • (1 : ℂ))) ^ 2) ∂complexVolume ℂ) atTop (𝓝 0) := by
    simpa using he.const_mul (L ^ 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
  · intro n
    apply integral_nonneg
    intro z
    exact mul_nonneg (hη0 z) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · intro n
    change (∫ z, η z * ((fderiv ℝ (g n) z (1 : ℂ)) ^ 2 +
      (fderiv ℝ (g n) z (Complex.I • (1 : ℂ))) ^ 2) ∂complexVolume ℂ) ≤
      L ^ 2 * ∫ z, η z * ((fderiv ℝ (u n) z (1 : ℂ)) ^ 2 +
      (fderiv ℝ (u n) z (Complex.I • (1 : ℂ))) ^ 2) ∂complexVolume ℂ
    rw [← integral_const_mul]
    apply integral_mono (hint n (g n) (hg n)) ((hint n (u n) (hu n)).const_mul (L ^ 2))
    intro z
    by_cases hz : z ∈ tsupport η
    · have h := hbound n z hz
      have hs : (deriv Real.smoothTransition (u n z + 3 / 2)) ^ 2 ≤ L ^ 2 := by
        nlinarith [abs_nonneg (deriv Real.smoothTransition (u n z + 3 / 2)), sq_abs (deriv Real.smoothTransition (u n z + 3 / 2))]
      dsimp only
      rw [hder, hder]
      have hp := mul_nonneg (hη0 z) (add_nonneg (sq_nonneg (fderiv ℝ (u n) z (1 : ℂ)))
        (sq_nonneg (fderiv ℝ (u n) z (Complex.I • (1 : ℂ)))))
      nlinarith [mul_nonneg hp (sub_nonneg.mpr hs)]
    · simp [image_eq_zero_of_notMem_tsupport hz]

end OTConverse
