module

public import KahlerExtension.Foundations.Obstacle.DilatedAverage

/-!
# Centered differences of smooth averages

In Lemma 2.2 averaging preserves the uniform upper difference
bound of the envelope.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  [BorelSpace E] {u : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] {C : ℝ} {k : E → ℝ}

/-- Averaging a continuous function at any scale `d` with a normalized nonnegative kernel
preserves the upper bound on centered second differences, with the same constant `C`. -/
theorem HasUpperDifference.dilated (h : HasUpperDifference C u)
    (hu : Continuous u) (hk : IsAverageKernel μ 1 k) (d : ℝ) :
    HasUpperDifference C (dilatedAverage μ k d u) := by
  intro x v
  have hi (z : E) : Integrable (fun y => u (z - d • y) * k y) μ := by
    have hcont : Continuous (fun y : E => u (z - d • y) * k y) :=
      (hu.comp (continuous_const.sub (continuous_const.smul continuous_id))).mul hk.2.1.continuous
    exact hcont.integrable_of_hasCompactSupport hk.2.2.1.mul_left
  have hkI : Integrable k μ := hk.2.1.continuous.integrable_of_hasCompactSupport hk.2.2.1
  have hpoint (y : E) :
      u (x + v - d • y) * k y + u (x - v - d • y) * k y ≤
        2 * (u (x - d • y) * k y) + (2 * C * ‖v‖ ^ 2) * k y := by
    have hh := h (x - d • y) v
    have h1 : x + v - d • y = (x - d • y) + v := by abel
    have h2 : x - v - d • y = (x - d • y) - v := by abel
    rw [← h1, ← h2] at hh
    have hh' := mul_le_mul_of_nonneg_right hh (hk.2.2.2.2.1 y)
    nlinarith
  have hm := integral_mono ((hi (x + v)).add (hi (x - v)))
    (((hi x).const_mul 2).add (hkI.const_mul (2 * C * ‖v‖ ^ 2))) hpoint
  have hl := integral_add (hi (x + v)) (hi (x - v))
  have hr := integral_add ((hi x).const_mul 2) (hkI.const_mul (2 * C * ‖v‖ ^ 2))
  change (∫ y, u (x + v - d • y) * k y + u (x - v - d • y) * k y ∂μ) ≤
    ∫ y, 2 * (u (x - d • y) * k y) + (2 * C * ‖v‖ ^ 2) * k y ∂μ at hm
  rw [hl, hr, integral_const_mul, integral_const_mul, hk.2.2.2.2.2.1] at hm
  simpa [dilatedAverage] using hm

end KahlerExtension
