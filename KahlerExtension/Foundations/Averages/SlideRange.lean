module

public import KahlerExtension.Foundations.Averages.Slide

/-!
# Local bounds for positive averages

A probability kernel preserves both bounds on its translated support.
Use this for the smooth limits in Lemma 3.4(b).
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {B : ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]
  {A r : ℝ} {k : E → ℝ} {x : E}

/-- If u has values in [A, B] on the closed ball of radius `r` about `x`, then so does its average
at `x` against a continuous nonnegative kernel of integral one with compact support in the closed
ball of radius `r` about 0. -/
theorem slide_range (hu : LocallyIntegrable u μ)
    (hk : Continuous k) (hc : HasCompactSupport k)
    (hs : tsupport k ⊆ closedBall (0 : E) r)
    (hp : ∀ z, 0 ≤ k z) (hi : (∫ y, k y ∂μ) = 1)
    (hb : ∀ z ∈ closedBall x r, u z ∈ Icc A B) :
    slide μ u k x ∈ Icc A B := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hki : Integrable k μ := hk.integrable_of_hasCompactSupport hc
  have hkt : Integrable (fun z => k (x - z)) μ :=
    (μ.measurePreserving_sub_left x).integrable_comp_of_integrable hki
  have hprod : Integrable (fun z => u z * k (x - z)) μ := by
    change ConvolutionExistsAt u k x (ContinuousLinearMap.lsmul ℝ ℝ) μ
    exact hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hu hk x
  have htrans : (∫ z, k (x - z) ∂μ) = 1 := by
    rw [integral_sub_left_eq_self k μ x, hi]
  have hpoint (z : E) : A * k (x - z) ≤ u z * k (x - z) ∧
      u z * k (x - z) ≤ B * k (x - z) := by
    by_cases hz : x - z ∈ tsupport k
    · have hzb : z ∈ closedBall x r := by
        have hh := hs hz
        simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hh
      have hzbound := hb z hzb
      exact ⟨mul_le_mul_of_nonneg_right hzbound.1 (hp (x - z)),
        mul_le_mul_of_nonneg_right hzbound.2 (hp (x - z))⟩
    · have hk0 := image_eq_zero_of_notMem_tsupport hz
      simp [hk0]
  have hl := integral_mono (hkt.const_mul A) hprod (fun z => (hpoint z).1)
  have hr := integral_mono hprod (hkt.const_mul B) (fun z => (hpoint z).2)
  rw [integral_const_mul, htrans, mul_one] at hl
  rw [integral_const_mul, htrans, mul_one] at hr
  exact ⟨hl, hr⟩

end KahlerExtension
