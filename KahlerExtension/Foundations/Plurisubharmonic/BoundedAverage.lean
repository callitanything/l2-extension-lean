module

public import KahlerExtension.Foundations.Averages.Mollify

/-!
# Smoothing bounded measurable functions

The regularizations in Lemmas 3.4 and 6.1 need the bounded
measurable variant of the estimates for smooth averages.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology ContinuousLinearMap
open scoped ContDiff Convolution ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u k : E → ℝ} {x : E} {r : ℝ}

/-- The convolution of a bounded measurable function with a smooth compactly supported kernel is
smooth. -/
theorem bounded_average_contDiff (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (hm : Measurable u) {C : ℝ} (hb : ∀ z, ‖u z‖ ≤ C) :
    ContDiff ℝ ∞ (smoothAverage μ k u) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hlocal : LocallyIntegrable u μ := by
    apply (continuous_const : Continuous (fun _ : E => C)).locallyIntegrable.mono hm.aestronglyMeasurable
    filter_upwards with z
    exact (hb z).trans (le_abs_self C)
  change ContDiff ℝ ∞ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u)
  exact hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hk hlocal

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
/-- Let `k` be a nonnegative continuous compactly supported kernel of integral one with support in
the closed ball of radius `r` about the origin. If a bounded measurable function `u` is at most
`M` on `closedBall x r`, then its average at `x` is at most `M`. -/
theorem bounded_average_le (hk : Continuous k) (hc : HasCompactSupport k)
    (hp : ∀ y, 0 ≤ k y) (hs : tsupport k ⊆ closedBall (0 : E) r)
    (hi : (∫ y, k y ∂μ) = 1)
    (hm : Measurable u) {C : ℝ} (hb : ∀ z, ‖u z‖ ≤ C)
    {M : ℝ} (hu : ∀ z ∈ closedBall x r, u z ≤ M) :
    smoothAverage μ k u x ≤ M := by
  have hki : Integrable k μ := hk.integrable_of_hasCompactSupport hc
  have hprod : Integrable (fun y => k y * u (x - y)) μ := by
    apply hki.mul_bdd ((hm.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun y => hb (x - y))
  have hupper : ∀ y, k y * u (x - y) ≤ M * k y := by
    intro y
    by_cases hy : y ∈ tsupport k
    · have hyr : ‖y‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hs hy
      have hxy : x - y ∈ closedBall x r := by simpa [mem_closedBall, dist_eq_norm] using hyr
      have hh := mul_le_mul_of_nonneg_left (hu _ hxy) (hp y)
      nlinarith
    · have hk0 := image_eq_zero_of_notMem_tsupport hy
      simp [hk0]
  calc
    smoothAverage μ k u x ≤ ∫ y, M * k y ∂μ :=
      integral_mono hprod (hki.const_mul M) hupper
    _ = M := by rw [integral_const_mul, hi]; ring

end KahlerExtension
