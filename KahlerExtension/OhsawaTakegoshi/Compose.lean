module

public import KahlerExtension.Foundations.ExtensionEstimate
public import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Chaining estimates along affine flags

In Lemma 2.3 the intermediate estimate is finite even for singular
weights. The constants in the two estimates multiply. This step uses
no smoothness of the parametrizations or of the weights.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace KahlerExtension

variable {E S T : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E]
  [NormedAddCommGroup S] [NormedSpace ℂ S] [MeasurableSpace S]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [MeasurableSpace T]
  {μ : Measure E} {ν : Measure S} {σ : Measure T}
  {D : Set E} {ι : S → E} {κ : T → S} {φ : E → EReal} {C K : ℝ≥0}

/-- Extension estimates compose. If the estimate holds from the section ι to D with constant C,
and from the section κ of ι⁻¹(D) to ι⁻¹(D) with constant K for the restricted weight, then it
holds from ι ∘ κ to D with constant C K. -/
theorem HasExtensionEstimate.comp (h : HasExtensionEstimate μ ν D ι φ C)
    (h' : HasExtensionEstimate ν σ (ι ⁻¹' D) κ (φ ∘ ι) K) :
    HasExtensionEstimate μ σ D (ι ∘ κ) φ (C * K) := by
  intro f hf hfin
  obtain ⟨g, hg, hgf, hbound⟩ := h' f hf hfin
  have hgfin : weightedIntegral ν (ι ⁻¹' D) g (φ ∘ ι) < ∞ :=
    lt_of_le_of_lt hbound (ENNReal.mul_lt_top (by simp) hfin)
  obtain ⟨F, hF, hFg, hFbound⟩ := h g hg hgfin
  refine ⟨F, hF, ?_, ?_⟩
  · intro x hx
    exact (hFg hx).trans (hgf hx)
  · calc
      _ ≤ (C : ℝ≥0∞) * weightedIntegral ν (ι ⁻¹' D) g (φ ∘ ι) := hFbound
      _ ≤ (C : ℝ≥0∞) * ((K : ℝ≥0∞) * weightedIntegral σ ((ι ∘ κ) ⁻¹' D) f (φ ∘ (ι ∘ κ))) :=
        mul_le_mul_right hbound _
      _ = _ := by simp [mul_assoc]

/-- An extension estimate with constant C holds with every larger constant K. -/
theorem HasExtensionEstimate.mono (h : HasExtensionEstimate μ ν D ι φ C)
    (hle : C ≤ K) : HasExtensionEstimate μ ν D ι φ K := by
  intro f hf hfin
  obtain ⟨F, hF, heq, hb⟩ := h f hf hfin
  refine ⟨F, hF, heq, hb.trans ?_⟩
  exact mul_le_mul_left (by exact_mod_cast hle) _

/-- If the section does not meet D, the extension estimate holds with every constant, including
zero. -/
theorem hasExtensionEstimate_of_empty (he : ι ⁻¹' D = ∅) :
    HasExtensionEstimate μ ν D ι φ C := by
  intro f hf hfin
  refine ⟨0, differentiableOn_const 0, ?_, ?_⟩
  · simp [he]
  · simp [weightedIntegral]

end KahlerExtension
