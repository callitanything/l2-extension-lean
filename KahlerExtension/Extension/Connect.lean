module

public import KahlerExtension.Foundations.ExtensionEstimate
public import KahlerExtension.Cutoffs.LocalContinuation

/-!
# From local removal on a section to the ambient estimate

Theorem 1.1 and Remark 7.2 of the manuscript, conditional on the indicated
analytic inputs. We keep the estimate on the larger domain explicit.
Open sets, continuity of the parametrization and upper semicontinuity of
the weight suffice for the transfer step.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace KahlerExtension

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [MeasurableSpace S]

variable [SecondCountableTopology S] [OpensMeasurableSpace S]
  {ν : Measure S} [ν.IsOpenPosMeasure]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} {ι : S → E} {D G : Set E}
  {φ ψ : E → EReal} {C : ℝ≥0}

/-- Transfer of the extension estimate from `G` to an open subset `D`. Let ψ be upper
semicontinuous on `G` with values less than ∞, and equal to φ on `D`. If square-integrable
holomorphic functions on the section of `D` extend locally across the missing part of the section
of `G`, then the estimate for `G` and ψ gives the estimate for `D` and φ with the same constant.
-/
theorem HasExtensionEstimate.of_local_removal (hest : HasExtensionEstimate μ ν G ι ψ C)
    (hD : IsOpen D) (hG : IsOpen G) (hDG : D ⊆ G) (hι : Continuous ι)
    (hψ : UpperSemicontinuousOn ψ G) (hfinite : ∀ x ∈ G, ψ x < ⊤)
    (hφ : EqOn ψ φ D)
    (hloc : HasLocalL2Removal ν (ι ⁻¹' D) (ι ⁻¹' G)) :
    HasExtensionEstimate μ ν D ι φ C := by
  apply hest.transfer hD.measurableSet hDG hφ
  apply hloc.continuation (hD.preimage hι) (hG.preimage hι) (preimage_mono hDG)
  · exact hψ.comp hι.continuousOn (fun _ hx => hx)
  · intro x hx
    exact hfinite (ι x) hx
  · intro x hx
    exact hφ hx

/-- The transfer of `HasExtensionEstimate.of_local_removal` for a bounded set `D` with
`D ⊆ G ⊆ closure D` and a constant that depends on the diameter. The sets `D` and `G` have the
same diameter, so the constant for `D` is `cost (diam D)`. -/
theorem extension_with_same_constant (hD : IsOpen D) (hG : IsOpen G)
    (hb : Bornology.IsBounded D) (hDG : D ⊆ G) (hGD : G ⊆ closure D)
    (hι : Continuous ι) (hψ : UpperSemicontinuousOn ψ G)
    (hfinite : ∀ x ∈ G, ψ x < ⊤) (hφ : EqOn ψ φ D)
    (hloc : HasLocalL2Removal ν (ι ⁻¹' D) (ι ⁻¹' G))
    (cost : ℝ → ℝ≥0)
    (hest : Bornology.IsBounded G → HasExtensionEstimate μ ν G ι ψ (cost (Metric.diam G))) :
    HasExtensionEstimate μ ν D ι φ (cost (Metric.diam D)) := by
  obtain ⟨hGb, hdiam⟩ := bounded_diam_of_sandwich hb hDG hGD
  have hresult := HasExtensionEstimate.of_local_removal (hest hGb) hD hG hDG hι hψ hfinite hφ hloc
  simpa only [hdiam] using hresult

end KahlerExtension
