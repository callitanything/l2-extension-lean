module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Interchanging two smoothings

In the regularity step of Lemma 3.1(b) of the manuscript we use two real
kernels. One reproduces holomorphic functions, the other gives an
approximation of the identity. They need not have the same shape.
-/

public section

open MeasureTheory Set Metric ContinuousLinearMap
open scoped Convolution

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℂ} {k : E → ℝ}

/-- The convolutions of a locally integrable function with two continuous compactly supported real
kernels commute. -/
theorem convolution_kernel_comm {l : E → ℝ}
    (hk : Continuous k) (hkc : HasCompactSupport k)
    (hl : Continuous l) (hlc : HasCompactSupport l)
    (hu : LocallyIntegrable u μ) :
    k ⋆[lsmul ℝ ℝ, μ] (l ⋆[lsmul ℝ ℝ, μ] u) =
      l ⋆[lsmul ℝ ℝ, μ] (k ⋆[lsmul ℝ ℝ, μ] u) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hassoc (a b : E → ℝ) (ha : Continuous a) (hac : HasCompactSupport a)
      (hb : Continuous b) (hbc : HasCompactSupport b) :
      ((a ⋆[mul ℝ ℝ, μ] b) ⋆[lsmul ℝ ℝ, μ] u) =
        a ⋆[lsmul ℝ ℝ, μ] (b ⋆[lsmul ℝ ℝ, μ] u) := by
    have han : HasCompactSupport (fun z => ‖a z‖) := hac.norm
    have hbn : HasCompactSupport (fun z => ‖b z‖) := hbc.norm
    have hun : LocallyIntegrable (fun z => ‖u z‖) μ := locallyIntegrableOn_univ.mp (hu.locallyIntegrableOn univ).norm
    have hgk := hbn.convolutionExists_left (mul ℝ ℝ) hb.norm hun
    have hconv : Continuous ((fun z => ‖b z‖) ⋆[mul ℝ ℝ, μ] fun z => ‖u z‖) :=
      hbn.continuous_convolution_left (mul ℝ ℝ) hb.norm hun
    have hfgk := han.convolutionExists_left (mul ℝ ℝ) ha.norm (hconv.locallyIntegrable (μ := μ))
    have hfg := hac.convolutionExists_left (mul ℝ ℝ) ha (hb.locallyIntegrable (μ := μ))
    ext z
    exact convolution_assoc (mul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ)
      (by intro a b c; simp [mul_smul]) ha.aestronglyMeasurable hb.aestronglyMeasurable
      hu.aestronglyMeasurable (Filter.Eventually.of_forall hfg)
      (Filter.Eventually.of_forall hgk) (hfgk z)
  have hc : k ⋆[mul ℝ ℝ, μ] l = l ⋆[mul ℝ ℝ, μ] k := by
    rw [← convolution_flip]
    rw [flip_mul]
  rw [← hassoc k l hk hkc hl hlc, ← hassoc l k hl hlc hk hkc, hc]

end KahlerExtension
