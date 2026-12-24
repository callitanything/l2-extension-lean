module

public import KahlerExtension.Foundations.Obstacle.DilatedAverage
public import KahlerExtension.Foundations.Levi.LocalLevi

/-!
# Levi form of the recentered average

For Lemma 2.2 rescale about a fixed point and move derivatives
to the fixed kernel. The coefficient is the square of the scale.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] {d : ℝ}
  {k : E → ℝ}

/-- For continuous `u` and `d > 0`, `d²` times the Levi form at `x` of the average of `u` at scale
`d` equals the Levi form at the origin of the convolution of the rescaled function
`z ↦ u (x + d z)` with the fixed kernel. -/
theorem dilatedAverage_levi (hu : Continuous u) (hk : IsAverageKernel μ 1 k)
    (hd : 0 < d) (x v : E) :
    d ^ 2 * leviValue (dilatedAverage μ k d u) x v =
      leviValue (slide μ (fun z => u (x + d • z)) k) 0 v := by
  let L : E →L[ℂ] E := (d : ℂ) • ContinuousLinearMap.id ℂ E
  have he : (fun z : E => dilatedAverage μ k d u (x + L z)) =
      slide μ (fun z => u (x + d • z)) k := by
    funext z
    simpa [L] using dilatedAverage_center μ k d u x z
  have hf : ContDiffAt ℝ 2 (dilatedAverage μ k d u) (x + L 0) :=
    (dilatedAverage_contDiff hu hk hd |>.of_le (by simp)).contDiffAt
  have hh := leviValue_affine x L 0 v hf
  rw [he] at hh
  simp only [map_zero, add_zero] at hh
  have hv : L v = (d : ℂ) • v := by simp [L]
  rw [hv, leviValue_smul] at hh
  simpa [Complex.normSq_apply, pow_two] using hh.symm

end KahlerExtension
