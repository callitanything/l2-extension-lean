module

public import KahlerExtension.Foundations.ExtensionEstimate
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Sections on which the weight is identically negative infinity

An exceptional case of Theorem 1.1 in the manuscript. On any open piece
where the weight is identically negative infinity, a continuous function
of finite weighted mass vanishes pointwise.
-/

public section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace KahlerExtension

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E]
  [NormedAddCommGroup S] [NormedSpace ℂ S] [MeasurableSpace S] {μ : Measure E} {ν : Measure S}
  {ι : S → E} {D : Set E} {X : Set S} {φ : E → EReal} {w : S → EReal} {f : S → ℂ}

omit [NormedSpace ℂ S] in
/-- If the weight is -∞ at every point of the open set `X`, then a continuous function with finite
weighted integral over `X` vanishes at every point of `X`. -/
theorem eqOn_zero_of_weight_bot [OpensMeasurableSpace S] [ν.IsOpenPosMeasure]
    (hX : IsOpen X) (hf : ContinuousOn f X) (hw : ∀ z ∈ X, w z = ⊥)
    (hint : weightedIntegral ν X f w < ∞) :
    EqOn f 0 X := by
  intro x hx
  by_contra hne
  let U : Set S := X ∩ f ⁻¹' ({0}ᶜ : Set ℂ)
  have hU : IsOpen U := hf.isOpen_inter_preimage hX isOpen_compl_singleton
  have hUpos : ν U ≠ 0 := hU.measure_ne_zero ν ⟨x, hx, hne⟩
  have htop : weightedIntegral ν U f w = ∞ := by
    unfold weightedIntegral
    calc
      (∫⁻ z in U, weightedDensity (f z) (w z) ∂ν) = ∫⁻ _ in U, ∞ ∂ν := by
        apply setLIntegral_congr_fun hU.measurableSet
        intro z hz
        change weightedDensity (f z) (w z) = ∞
        rw [hw z hz.1]
        exact weightedDensity_bot hz.2
      _ = ∞ := by rw [setLIntegral_const, ENNReal.top_mul hUpos]
  have hle : weightedIntegral ν U f w ≤ weightedIntegral ν X f w :=
    weightedIntegral_mono_set inter_subset_left
  rw [htop] at hle
  exact (not_lt_of_ge hle) hint

/-- If the weight is -∞ at every point of `D` and the section of `D` is open, then the extension
estimate holds with every constant. -/
theorem hasExtensionEstimate_of_weight_bot [OpensMeasurableSpace S] [ν.IsOpenPosMeasure]
    (hX : IsOpen (ι ⁻¹' D)) (hw : ∀ z ∈ D, φ z = ⊥) (C : ℝ≥0) :
    HasExtensionEstimate μ ν D ι φ C := by
  intro f hf hfin
  have hz : EqOn f 0 (ι ⁻¹' D) :=
    eqOn_zero_of_weight_bot hX hf.continuousOn (fun z hz => hw (ι z) hz) hfin
  refine ⟨0, differentiableOn_const 0, ?_, ?_⟩
  · intro x hx
    exact (hz hx).symm
  · simp [weightedIntegral]

end KahlerExtension
