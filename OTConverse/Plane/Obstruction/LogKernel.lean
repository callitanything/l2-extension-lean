module

public import KahlerExtension.Foundations.Levi.RadialLog
public import KahlerExtension.Foundations.Plurisubharmonic.LeviPSH
public import KahlerExtension.Foundations.Plurisubharmonic.Local
public import KahlerExtension.Foundations.Plurisubharmonic.TruncateWeight
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Truncated logarithmic kernels -/

public section
noncomputable section

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal
open KahlerExtension

namespace OTConverse

/-- The logarithmic distance to a point is plurisubharmonic away from that point. -/
theorem log_distance_psh (a : ℂ) :
    IsPSHOn (fun z : ℂ => (Real.log ‖z - a‖ : EReal)) ({a}ᶜ) := by
  apply IsPSHOn.of_local isClosed_singleton.isOpen_compl
  intro y hy
  have hya : y ≠ a := by simpa using hy
  let r : ℝ := dist y a / 3
  have hr : 0 < r := div_pos (dist_pos.mpr hya) (by norm_num)
  let b : ContDiffBump y := ⟨r, 2 * r, hr, by linarith⟩
  let L : ℂ → ℝ := fun z => Real.log ‖z - a‖
  let G : ℂ → ℝ := fun z => b z * L z
  have hga : ContDiff ℝ 2 G := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hza : z = a
    · subst z
      have hdist : 2 * r < dist a y := by
        rw [dist_comm]
        dsimp [r]
        linarith [dist_pos.mpr hya]
      have he : G =ᶠ[𝓝 a] (fun _ => 0) := by
        filter_upwards [isOpen_Ioi.preimage (continuous_id.dist continuous_const) |>.mem_nhds hdist] with z hz
        have hz' : b z = 0 := b.zero_of_le_dist (le_of_lt hz)
        simp [G, hz']
      exact contDiffAt_const.congr_of_eventuallyEq he
    · have hl := (radial_log_levi (p := a) hza).1
      exact b.contDiff.contDiffAt.mul hl
  have hb (z : ℂ) (hz : z ∈ ball y r) : b z = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hz)
  have hba : a ∉ ball y r := by
    change ¬ dist a y < r
    rw [dist_comm]
    dsimp [r]
    linarith [dist_pos.mpr hya]
  have hle (z : ℂ) (hz : z ∈ ball y r) : leviValue L z 1 = 0 := by
    have hza : z ≠ a := by intro h; subst z; exact hba hz
    have hh := (radial_log_levi (p := a) hza).2
    have hs := leviValue_smul L z (z - a) ((z - a)⁻¹)
    have hmul : (z - a)⁻¹ • (z - a) = (1 : ℂ) := by simp [smul_eq_mul, sub_ne_zero.mpr hza]
    rw [hmul, hh, mul_zero] at hs
    exact hs
  have hGpsh : IsPSHOn (fun z => (G z : EReal)) (ball y r) := by
    apply isPSHOn_of_levi hga
    intro z hz v
    have he : G =ᶠ[𝓝 z] L := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      simp [G, hb w hw]
    have hlev : leviValue G z v = leviValue L z v := by
      simp only [leviValue, secondReal, he.fderiv.fderiv_eq]
    rw [hlev]
    have hs := leviValue_smul L z (1 : ℂ) v
    simp only [smul_eq_mul, mul_one, hle z hz, mul_zero] at hs
    rw [hs]
  refine ⟨ball y r, isOpen_ball, mem_ball_self hr, ?_⟩
  apply hGpsh.congr
  intro z hz
  simp [G, L, hb z hz]

/-- A logarithmic distance truncated below at a positive radius is globally plurisubharmonic. -/
theorem truncated_log_distance_psh (a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    IsPSHOn (fun z : ℂ => (Real.log (max δ (dist z a)) : EReal)) univ := by
  apply IsPSHOn.of_local isOpen_univ
  intro y _
  by_cases hya : y = a
  · subst y
    refine ⟨ball a δ, isOpen_ball, mem_ball_self hδ, ?_⟩
    apply (isPSHOn_const (Real.log δ : EReal) (EReal.coe_lt_top _) (ball a δ)).congr
    intro z hz
    have hz' : dist z a ≤ δ := (mem_ball.mp hz).le
    simp [max_eq_left hz']
  · refine ⟨{a}ᶜ, isClosed_singleton.isOpen_compl, ?_, ?_⟩
    · simpa using hya
    · apply ((isPSHOn_const (Real.log δ : EReal) (EReal.coe_lt_top _) ({a}ᶜ)).sup
        (log_distance_psh a)).congr
      intro z hz
      have hza : z ≠ a := by simpa using hz
      have hd : 0 < dist z a := dist_pos.mpr hza
      change max (Real.log δ : EReal) (Real.log ‖z - a‖ : EReal) = (Real.log (max δ (dist z a)) : EReal)
      by_cases h : dist z a ≤ δ
      · have hlog : Real.log ‖z - a‖ ≤ Real.log δ := by
          apply Real.log_le_log
          · simpa [dist_eq_norm] using hd
          · simpa [dist_eq_norm] using h
        rw [max_eq_left (EReal.coe_le_coe_iff.mpr hlog), max_eq_left h]
      · have h' : δ ≤ dist z a := le_of_not_ge h
        have hlog : Real.log δ ≤ Real.log ‖z - a‖ := by
          apply Real.log_le_log hδ
          simpa [dist_eq_norm] using h'
        rw [max_eq_right (EReal.coe_le_coe_iff.mpr hlog), max_eq_right h']
        simp [dist_eq_norm]

end OTConverse
