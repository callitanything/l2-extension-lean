module

public import KahlerExtension.Foundations.Obstacle.ObstacleBase
public import KahlerExtension.Foundations.Averages.KernelFamily
public import KahlerExtension.Foundations.Averages.SlideLevi

/-!
# Smooth averages at a variable scale

Use a fixed kernel in the proof of Lemma 2.2. Recentering and
rescaling the function permits differentiation on the kernel
without estimates for the normalization at small radii.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] {d : ℝ}
  {k : E → ℝ}

/-- Smooth the input at scale d using a fixed kernel on the unit ball. -/
def dilatedAverage (μ : Measure E) (k : E → ℝ) (d : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  ∫ y, u (x - d • y) * k y ∂μ

/-- The average of `u` at scale `d`, evaluated at `x + d w`, is the convolution of the rescaled
function `z ↦ u (x + d z)` with the fixed kernel, evaluated at `w`. -/
theorem dilatedAverage_center (μ : Measure E) [μ.IsAddHaarMeasure] (k : E → ℝ) (d : ℝ) (u : E → ℝ)
    (x w : E) :
    dilatedAverage μ k d u (x + d • w) = slide μ (fun z => u (x + d • z)) k w := by
  unfold dilatedAverage slide
  have hh := integral_sub_left_eq_self (fun z : E => u (x + d • z) * k (w - z)) μ w
  rw [← hh]
  apply integral_congr_ae
  filter_upwards with z
  have he : w - (w - z) = z := by abel
  rw [he, smul_sub]
  congr 2; abel

/-- The average of a continuous function at a scale `d > 0` is smooth. -/
theorem dilatedAverage_contDiff (hu : Continuous u) (hk : IsAverageKernel μ 1 k)
    (hd : 0 < d) : ContDiff ℝ ∞ (dilatedAverage μ k d u) := by
  let v : E → ℝ := fun z => u (d • z)
  have hv : Continuous v := hu.comp (continuous_const.smul continuous_id)
  have hs := slide_contDiff (μ := μ) hv.locallyIntegrable hk.2.1 hk.2.2.1
  have he (z : E) : dilatedAverage μ k d u z = slide μ v k (d⁻¹ • z) := by
    have hh := dilatedAverage_center μ k d u (0 : E) (d⁻¹ • z)
    have hz : (0 : E) + d • (d⁻¹ • z) = z := by
      simp [smul_smul, ne_of_gt hd]
    simpa [v, hz] using hh
  have hcont : ContDiff ℝ ∞ (fun z : E => d⁻¹ • z) := contDiff_const.smul contDiff_id
  have hh : dilatedAverage μ k d u = (slide μ v k) ∘ (fun z : E => d⁻¹ • z) := by
    funext z
    exact he z
  rw [hh]
  exact hs.comp hcont

end KahlerExtension
