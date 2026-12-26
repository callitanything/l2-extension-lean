module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Oscillation controlled by the integral of the derivative -/

public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped Interval

namespace OTConverse

/-- If a continuously differentiable function vanishes somewhere in a compact interval, its
absolute value anywhere on the interval is bounded by the integral of the absolute derivative. -/
theorem abs_le_integral_abs_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {a b x y : ℝ}
    (hxy : x ∈ Icc a b) (hyy : y ∈ Icc a b) (hy : g y = 0) :
    |g x| ≤ ∫ t in a..b, |deriv g t| := by
  have hab : a ≤ b := hxy.1.trans hxy.2
  have hi : IntervalIntegrable (fun t => |deriv g t|) volume a b :=
    (hg.continuous_deriv (by norm_num)).abs.intervalIntegrable _ _
  have hnon : 0 ≤ᵐ[volume.restrict (Ioc a b)] (fun t => |deriv g t|) :=
    Filter.Eventually.of_forall fun t => abs_nonneg _
  by_cases h : x ≤ y
  · have hf := intervalIntegral.integral_deriv_eq_sub
      (f := g) (a := x) (b := y) (fun z _ => hg.differentiable (by norm_num) z)
      ((hg.continuous_deriv (by norm_num)).intervalIntegrable x y)
    have hs := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := deriv g) h
    rw [hf, hy, zero_sub, norm_neg, Real.norm_eq_abs] at hs
    have hm := intervalIntegral.integral_mono_interval hxy.1 h hyy.2 hnon hi
    exact hs.trans hm
  · have h' : y ≤ x := le_of_not_ge h
    have hf := intervalIntegral.integral_deriv_eq_sub
      (f := g) (a := y) (b := x) (fun z _ => hg.differentiable (by norm_num) z)
      ((hg.continuous_deriv (by norm_num)).intervalIntegrable y x)
    have hs := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := deriv g) h'
    rw [hf, hy, sub_zero, Real.norm_eq_abs] at hs
    have hm := intervalIntegral.integral_mono_interval hyy.1 h' hxy.2 hnon hi
    exact hs.trans hm


/-- A function with a zero in an interval has a fixed deficit-or-variation lower bound. -/
theorem interval_deficit_or_variation {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {a b y : ℝ}
    (hy : y ∈ Icc a b) (hgy : g y = 0) :
    b - a ≤ (∫ t in a..b, (1 - g t)) + (b - a) * ∫ t in a..b, |deriv g t| := by
  have hab : a ≤ b := hy.1.trans hy.2
  let A := ∫ t in a..b, |deriv g t|
  have hgi : IntervalIntegrable (fun t => 1 - g t) volume a b :=
    (continuous_const.sub hg.continuous).intervalIntegrable _ _
  have hmono : (∫ _ in a..b, (1 : ℝ)) ≤ ∫ t in a..b, (1 - g t) + A := by
    apply intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b)
      (hgi.add intervalIntegrable_const)
    intro t ht
    have hh := abs_le_integral_abs_deriv hg ht hy hgy
    have hg' := le_abs_self (g t)
    change |g t| ≤ A at hh
    linarith
  rw [intervalIntegral.integral_add hgi intervalIntegrable_const] at hmono
  simpa [intervalIntegral.integral_const, smul_eq_mul, A] using hmono

end OTConverse
