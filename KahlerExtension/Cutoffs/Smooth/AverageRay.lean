module

public import KahlerExtension.Foundations.Averages.Mollify
public import KahlerExtension.Cutoffs.Distance.Tangent

/-!
# Directional estimates survive smoothing

The input for Lemma 3.1(a) is one bound on translated finite differences,
valid for all points in the support of the kernel.
-/

public section

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {k f : E → ℝ} {x v : E} {r c : ℝ}

/-- Let k be a smooth nonnegative kernel of integral one supported in the r-ball about 0, and f
continuous. If for all small t > 0 the increments satisfy |f(x + t v - y) - f(x - y)| ≤ t c for
every y in that ball, then the average of f with kernel k has derivative at most c in absolute
value at x in the direction v. -/
theorem smoothAverage_fderiv_le (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hkn : ∀ y, 0 ≤ k y) (hki : (∫ y, k y ∂μ) = 1) (hs : Function.support k ⊆ ball (0 : E) r)
    (hf : Continuous f)
    (hb : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y ∈ ball (0 : E) r,
      |f (x + t • v - y) - f (x - y)| ≤ t * c) :
    |fderiv ℝ (smoothAverage μ k f) x v| ≤ c := by
  apply abs_fderiv_le_of_ray_bound (smoothAverage_contDiff hk hkc hf |>.differentiable (by simp) |>.differentiableAt)
  intro ε hε
  filter_upwards [hb, self_mem_nhdsWithin] with t ht ht0
  have htpos : 0 < t := ht0
  have hkint : Integrable k μ := hk.continuous.integrable_of_hasCompactSupport hkc
  have hprod (z : E) : Integrable (fun y => k y * f (z - y)) μ :=
    (hk.continuous.mul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hkc.mul_right
  have hdiff : Integrable (fun y => k y * (f (x + t • v - y) - f (x - y))) μ := by
    convert (hprod (x + t • v)).sub (hprod x) using 1
    ext y
    simp only [Pi.sub_apply]
    ring
  have hpoint (y : E) : |k y * (f (x + t • v - y) - f (x - y))| ≤ k y * (t * c) := by
    by_cases hy : y ∈ Function.support k
    · rw [abs_mul, abs_of_nonneg (hkn y)]
      exact mul_le_mul_of_nonneg_left (ht y (hs hy)) (hkn y)
    · have hy0 : k y = 0 := Function.notMem_support.mp hy
      simp [hy0]
  calc
    |smoothAverage μ k f (x + t • v) - smoothAverage μ k f x| =
        |∫ y, k y * (f (x + t • v - y) - f (x - y)) ∂μ| := by
          unfold smoothAverage
          rw [← integral_sub (hprod _) (hprod _)]
          congr 1
          congr 1
          ext y
          ring
    _ ≤ ∫ y, |k y * (f (x + t • v - y) - f (x - y))| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, k y * (t * c) ∂μ := integral_mono hdiff.abs (hkint.mul_const _) hpoint
    _ = t * c := by rw [integral_mul_const, hki, one_mul]
    _ ≤ t * (c + ε) := by nlinarith

end KahlerExtension
