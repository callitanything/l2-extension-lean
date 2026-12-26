module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # A smooth convex ramp -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff Interval

namespace OTConverse

/-- The integral of the smooth increasing transition. -/
def smoothRamp (t : ℝ) : ℝ := ∫ x in 0..t, Real.smoothTransition x

/-- The derivative of the ramp is the smooth transition. -/
theorem smoothRamp_hasDerivAt (t : ℝ) : HasDerivAt smoothRamp (Real.smoothTransition t) t := by
  have hc : Continuous Real.smoothTransition := (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

/-- The ramp is infinitely smooth, with first derivative between zero and one and
nonnegative second derivative. -/
theorem smoothRamp_properties : ContDiff ℝ ∞ smoothRamp ∧
    (∀ t, 0 ≤ deriv smoothRamp t ∧ deriv smoothRamp t ≤ 1 ∧
      0 ≤ deriv (deriv smoothRamp) t) := by
  have heq : deriv smoothRamp = Real.smoothTransition := by
    funext t
    exact (smoothRamp_hasDerivAt t).deriv
  have hd : Differentiable ℝ smoothRamp := fun t => (smoothRamp_hasDerivAt t).differentiableAt
  refine ⟨contDiff_infty_iff_deriv.mpr ⟨hd, ?_⟩, ?_⟩
  · rw [heq]
    exact Real.smoothTransition.contDiff
  · intro t
    rw [heq]
    exact ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t,
      Real.smoothTransition.monotone.deriv_nonneg⟩

/-- The ramp vanishes on the negative half-line. -/
theorem smoothRamp_zero {t : ℝ} (ht : t ≤ 0) : smoothRamp t = 0 := by
  unfold smoothRamp
  have h : (∫ x in 0..t, Real.smoothTransition x) = ∫ _ in 0..t, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    apply Real.smoothTransition.zero_of_nonpos
    have hx' : x ∈ Icc t 0 := by simpa [uIcc_of_ge ht] using hx
    exact hx'.2
  simpa using h

/-- The smooth ramp is nonnegative. -/
theorem smoothRamp_nonneg (t : ℝ) : 0 ≤ smoothRamp t := by
  by_cases ht : t ≤ 0
  · rw [smoothRamp_zero ht]
  · exact intervalIntegral.integral_nonneg (le_of_lt (lt_of_not_ge ht))
      (fun x _ => Real.smoothTransition.nonneg x)

/-- Beyond one the ramp is affine with slope one. -/
theorem smoothRamp_affine {t : ℝ} (ht : 1 ≤ t) :
    smoothRamp t = smoothRamp 1 + (t - 1) := by
  have hc : Continuous Real.smoothTransition := (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).continuous
  have h := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 1)
    (hc.intervalIntegrable (μ := volume) 1 t)
  have h1 : (∫ x in (1 : ℝ)..t, Real.smoothTransition x) = t - 1 := by
    calc
      _ = ∫ _ in (1 : ℝ)..t, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hx' : x ∈ Icc 1 t := by simpa [uIcc_of_le ht] using hx
        exact Real.smoothTransition.one_of_one_le hx'.1
      _ = t - 1 := by simp
  change smoothRamp 1 + _ = smoothRamp t at h
  rw [h1] at h
  linarith

/-- The affine defect of the ramp is between zero and one. -/
theorem smoothRamp_one_bounds : 0 ≤ smoothRamp 1 ∧ smoothRamp 1 ≤ 1 := by
  have hc : Continuous Real.smoothTransition := (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).continuous
  constructor
  · exact intervalIntegral.integral_nonneg (by norm_num) (fun x _ => Real.smoothTransition.nonneg x)
  · have h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hc.intervalIntegrable (μ := volume) 0 1) (continuous_const.intervalIntegrable (μ := volume) 0 1)
      (fun x _ => Real.smoothTransition.le_one x)
    simpa [smoothRamp] using h

end OTConverse
