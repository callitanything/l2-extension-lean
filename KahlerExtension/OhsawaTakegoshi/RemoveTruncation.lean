module

public import KahlerExtension.OhsawaTakegoshi.Normal
public import KahlerExtension.OhsawaTakegoshi.TruncatedFamily
public import KahlerExtension.Foundations.ExtensionEstimate

/-!
# Removal of the lower bound on weights

Remark 2.4 in the ambient space and on the section. The same constant
works at every finite truncation and in the limit. No hypothesis on the
intersection with the pole set is required.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [MeasurableSpace S]
  {ν : Measure S} {D : Set E} {φ : E → EReal} {ι : S → E} {C : ℝ≥0}

/-- Let φ be plurisubharmonic on the open set D. If the extension estimate holds with constant C
for every truncated weight max (φ, -n), then it holds for φ with the same constant. -/
theorem hasExtensionEstimate_of_truncations (hD : IsOpen D) (hφ : IsPSHOn φ D)
    (h : ∀ n : ℕ, HasExtensionEstimate μ ν D ι (truncateWeight φ n) C) :
    HasExtensionEstimate μ ν D ι φ C := by
  intro f hf hfin
  let A : ℝ≥0∞ := (C : ℝ≥0∞) * weightedIntegral ν (ι ⁻¹' D) f (φ ∘ ι)
  have hA : A < ∞ := ENNReal.mul_lt_top (by simp) hfin
  have hex (n : ℕ) : ∃ F : E → ℂ, DifferentiableOn ℂ F D ∧ EqOn (F ∘ ι) f (ι ⁻¹' D) ∧
      weightedIntegral μ D F (truncateWeight φ n) ≤ A := by
    have hin : weightedIntegral ν (ι ⁻¹' D) f ((truncateWeight φ n) ∘ ι) ≤
        weightedIntegral ν (ι ⁻¹' D) f (φ ∘ ι) := by
      exact weightedIntegral_truncate_le ν (ι ⁻¹' D) f (φ ∘ ι) n
    obtain ⟨F, hF, hEq, hBound⟩ := h n f hf (lt_of_le_of_lt hin hfin)
    refine ⟨F, hF, hEq, hBound.trans ?_⟩
    exact mul_le_mul_right hin _
  choose F hF hEq hBound using hex
  have hlocal := locallyBoundedFamily_of_truncations hD hF hφ hA hBound
  obtain ⟨σ, G, hσ, hG, hlim⟩ := hlocal.holomorphic_subseq hD hF
  refine ⟨G, hG, ?_, ?_⟩
  · intro z hz
    have ht := hlim (ι z) hz
    have he : (fun n => F (σ n) (ι z)) = fun _ => f z := by
      funext n
      exact hEq (σ n) hz
    rw [he] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
  · apply weightedIntegral_le_of_tendsto hD.measurableSet
    · intro n
      exact aemeasurable_weightedDensity hD (hF (σ n)).continuousOn (hφ.truncate (σ n)).1
    · exact hlim
    · intro z hz
      exact (truncateWeight_tendsto φ z).comp hσ.tendsto_atTop
    · exact Filter.Eventually.of_forall fun n => hBound (σ n)

end KahlerExtension
