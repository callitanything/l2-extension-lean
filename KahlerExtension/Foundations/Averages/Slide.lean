module

public import KahlerExtension.Foundations.Averages.Mollify

/-!
# Differentiating the convolution on its test factor

A fixed compact kernel translates inside the smaller ball in
Lemma 3.4(b). The input need only be locally integrable.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal
open scoped Convolution

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] {k : E → ℝ}

/-- Convolution with a test in the second factor. -/
def slide (μ : Measure E) (u k : E → ℝ) (x : E) : ℝ :=
  ∫ z, u z * k (x - z) ∂μ

omit [FiniteDimensional ℂ E] [μ.IsAddHaarMeasure] in
/-- The convolution of a locally integrable function with a smooth kernel of compact support is
smooth. -/
theorem slide_contDiff (hu : LocallyIntegrable u μ) (hk : ContDiff ℝ ∞ k)
    (hc : HasCompactSupport k) :
    ContDiff ℝ ∞ (slide μ u k) := by
  change ContDiff ℝ ∞ (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] k)
  exact hc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hu hk

/-- The derivative of the convolution of a locally integrable function with a smooth kernel of
compact support is the convolution with the derivative of the kernel. -/
theorem slide_deriv (hu : LocallyIntegrable u μ) (hk : ContDiff ℝ ∞ k)
    (hc : HasCompactSupport k) (x v : E) :
    fderiv ℝ (slide μ u k) x v =
      slide μ u (fun z => fderiv ℝ k z v) x := by
  change fderiv ℝ (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] k) x v = _
  rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hu
    (hk.of_le (by simp)) x).fderiv]
  rw [convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hu (hc.fderiv ℝ)
    (hk.continuous_fderiv (by simp)) x v]
  rfl

end KahlerExtension
