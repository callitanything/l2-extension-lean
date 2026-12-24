module

public import KahlerExtension.Foundations.Averages.Slide

/-!
# Commuting smooth real averages

Use the double smoothing of Lemma 3.1(b) for scalar real functions in Lemma 3.4(b).
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal
open scoped Convolution

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] {k : E → ℝ}

/-- Convolutions of a locally integrable function with two continuous kernels of compact support
commute. -/
theorem slide_swap {l : E → ℝ}
    (hk : Continuous k) (hc : HasCompactSupport k)
    (hl : Continuous l) (hlc : HasCompactSupport l)
    (hu : LocallyIntegrable u μ) :
    slide μ (slide μ u k) l = slide μ (slide μ u l) k := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hassoc (a b : E → ℝ) (ha : Continuous a) (hac : HasCompactSupport a)
      (hb : Continuous b) (hbc : HasCompactSupport b) :
      ((a ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] b) ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] u) =
        a ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] (b ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] u) := by
    have han : HasCompactSupport (fun z => ‖a z‖) := hac.norm
    have hbn : HasCompactSupport (fun z => ‖b z‖) := hbc.norm
    have hun : LocallyIntegrable (fun z => ‖u z‖) μ :=
      locallyIntegrableOn_univ.mp (hu.locallyIntegrableOn univ).norm
    have hgk := hbn.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hb.norm hun
    have hconv : Continuous ((fun z => ‖b z‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] fun z => ‖u z‖) :=
      hbn.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hb.norm hun
    have hfgk := han.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) ha.norm (hconv.locallyIntegrable (μ := μ))
    have hfg := hac.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) ha (hb.locallyIntegrable (μ := μ))
    ext z
    exact convolution_assoc (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
      (by intro a b c; simp [mul_assoc]) ha.aestronglyMeasurable hb.aestronglyMeasurable
      hu.aestronglyMeasurable (Filter.Eventually.of_forall hfg)
      (Filter.Eventually.of_forall hgk) (hfgk z)
  have hcomm : k ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] l = l ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] k := by
    rw [← convolution_flip]
    rw [ContinuousLinearMap.flip_mul]
  have hflip (f g : E → ℝ) : slide μ f g = g ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] f := by
    change f ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] g = _
    rw [← convolution_flip, ContinuousLinearMap.flip_mul]
  rw [hflip u k, hflip u l, hflip (k ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] u) l,
    hflip (l ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] u) k,
    ← hassoc l k hl hlc hk hc, ← hassoc k l hk hc hl hlc, hcomm]

end KahlerExtension
