module

public import KahlerExtension.Foundations.Plurisubharmonic.ScalePSH
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Positive coefficients that suppress varying finite values -/

public section
noncomputable section

open Set MeasureTheory Metric Filter Topology KahlerExtension

namespace OTConverse

/-- Any sequence of finite extended-real values can be multiplied by positive real coefficients so
that the products tend to zero. -/
theorem exists_positive_attenuation (u : ℕ → EReal)
    (hu : ∀ n, u n ≠ ⊥ ∧ u n ≠ ⊤) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧
      Tendsto (fun n => (ε n : EReal) * u n) atTop (𝓝 0) := by
  let e : ℕ → ℝ := fun n => (1 / ((n : ℝ) + 1)) / (|(u n).toReal| + 1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
      tendsto_natCast_atTop_atTop
  have hbase : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hbound (n : ℕ) : |e n * (u n).toReal| ≤ 1 / ((n : ℝ) + 1) := by
    have hA : 0 < (n : ℝ) + 1 := by positivity
    have hB : 0 < |(u n).toReal| + 1 := by positivity
    rw [abs_mul, abs_of_pos (he n)]
    dsimp [e]
    have hfrac : |(u n).toReal| / (|(u n).toReal| + 1) ≤ 1 := by
      rw [div_le_one hB]
      linarith
    calc
      (1 / ((n : ℝ) + 1)) / (|(u n).toReal| + 1) * |(u n).toReal| =
          (1 / ((n : ℝ) + 1)) * (|(u n).toReal| / (|(u n).toReal| + 1)) := by ring
      _ ≤ (1 / ((n : ℝ) + 1)) * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = _ := by ring
  have hreal : Tendsto (fun n => e n * (u n).toReal) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall fun n => by simpa [Real.norm_eq_abs] using hbound n) hbase
  refine ⟨e, he, ?_⟩
  have hcoe : Tendsto (fun n => ((e n * (u n).toReal : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) := by
    simpa only [Function.comp_def, EReal.coe_zero] using
      (continuous_coe_real_ereal.tendsto (0 : ℝ)).comp hreal
  convert hcoe using 1
  funext n
  rw [EReal.coe_mul, EReal.coe_toReal (hu n).2 (hu n).1]

end OTConverse
