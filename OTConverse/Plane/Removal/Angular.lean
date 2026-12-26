module

public import OTConverse.Plane.Removal.Oscillation
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Derivatives along circles

Parametrizing a circle transfers the interval oscillation estimate to a bound on the deficit
and variation of the cutoff when the circle meets its zero set.
-/

public section
noncomputable section

open Complex Metric Set MeasureTheory Filter Topology
open scoped Interval

namespace OTConverse

/-- A real linear functional on the complex plane is bounded by its two coordinate values. -/
theorem real_functional_plane_bound (L : ℂ →L[ℝ] ℝ) (v : ℂ) :
    |L v| ≤ ‖v‖ * (|L 1| + |L Complex.I|) := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp
  have hL : L v = v.re * L 1 + v.im * L Complex.I := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    simp [smul_eq_mul]
  rw [hL]
  calc
    _ ≤ |v.re * L 1| + |v.im * L Complex.I| := abs_add_le _ _
    _ = |v.re| * |L 1| + |v.im| * |L Complex.I| := by rw [abs_mul, abs_mul]
    _ ≤ ‖v‖ * |L 1| + ‖v‖ * |L Complex.I| := by
      exact add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm v) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm v) (abs_nonneg _))
    _ = _ := by ring

/-- The derivative of a smooth function along a circle is bounded by the radius times the sum of
its two planar coordinate derivatives. -/
theorem circle_deriv_bound {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (r t : ℝ) :
    |deriv (fun s => f (circleMap 0 r s)) t| ≤ |r| *
      (|fderiv ℝ f (circleMap 0 r t) (1 : ℂ)| +
       |fderiv ℝ f (circleMap 0 r t) Complex.I|) := by
  have hd := ((hf.differentiable (by norm_num) (circleMap 0 r t)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_circleMap 0 r t)).deriv
  change deriv (fun s => f (circleMap 0 r s)) t = _ at hd
  rw [hd]
  have h := real_functional_plane_bound (fderiv ℝ f (circleMap 0 r t)) (circleMap 0 r t * Complex.I)
  simpa [norm_mul] using h

/-- A point on a positive-radius circle is reached at an angle between minus pi and pi. -/
theorem sphere_has_angle {K : Set ℂ} {r : ℝ} (_hr : 0 < r)
    (h : ¬ Disjoint (sphere (0 : ℂ) r) K) :
    ∃ t ∈ Icc (-Real.pi) Real.pi, circleMap 0 r t ∈ K := by
  obtain ⟨z, hzs, hzK⟩ := Set.not_disjoint_iff.mp h
  have hzr : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hzs
  refine ⟨Complex.arg z, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
  have he : circleMap 0 r (Complex.arg z) = z := by
    rw [circleMap_zero, ← hzr]
    exact Complex.norm_mul_exp_arg_mul_I z
  simpa only [he] using hzK

/-- If a smooth function vanishes at a point on a circle of radius at most R, then its angular
average deficit plus a multiple of its coordinate variation has a uniform positive lower bound. -/
theorem circle_deficit_or_variation {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hzero : ∃ t ∈ Icc (-Real.pi) Real.pi, f (circleMap 0 r t) = 0) :
    2 * Real.pi ≤ (∫ t in (-Real.pi)..Real.pi, 1 - f (circleMap 0 r t)) +
      (2 * Real.pi * R) * ∫ t in (-Real.pi)..Real.pi,
        (|fderiv ℝ f (circleMap 0 r t) (1 : ℂ)| +
         |fderiv ℝ f (circleMap 0 r t) Complex.I|) := by
  obtain ⟨y, hy, hfy⟩ := hzero
  let g : ℝ → ℝ := fun t => f (circleMap 0 r t)
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_circleMap 0 r)
  have hh := interval_deficit_or_variation hg hy hfy
  have hgrad : Continuous (fun t : ℝ => |fderiv ℝ f (circleMap 0 r t) (1 : ℂ)| +
      |fderiv ℝ f (circleMap 0 r t) Complex.I|) := by
    have hfd (v : ℂ) : Continuous (fun z => fderiv ℝ f z v) :=
      (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (((hfd 1).comp (continuous_circleMap 0 r)).abs).add
      (((hfd Complex.I).comp (continuous_circleMap 0 r)).abs)
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
    ((hg.continuous_deriv (by norm_num)).abs.intervalIntegrable _ _)
    ((hgrad.const_mul R).intervalIntegrable _ _)
    (fun t _ => by
      have h := circle_deriv_bound hf r t
      rw [abs_of_pos hr] at h
      exact h.trans (mul_le_mul_of_nonneg_right hrR (add_nonneg (abs_nonneg _) (abs_nonneg _))))
  rw [intervalIntegral.integral_const_mul] at hi
  have hp : 0 ≤ 2 * Real.pi := by positivity
  dsimp [g] at hh
  nlinarith

end OTConverse
