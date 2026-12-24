module

public import KahlerExtension.Contact.Metric.PlaneMetric
public import KahlerExtension.Contact.PlaneEstimates.SmoothPlanes
public import KahlerExtension.Ambient.Region

/-!
# The metric at a contact point of the ambient region

The implication from the restricted smooth cases of Lemma 6.1 to the
coefficient and closedness statements of Lemma 6.2. A bound uniform over
the translations of each plane is enough.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

/-- A common compact set and an open set of pairs covered by good planes. -/
def HasSmoothContactEstimates (D N G : Set E) : Prop :=
  ∃ F : Set E, IsCompact F ∧ F ⊆ G ∧ ∃ W : Set (E × E), IsOpen W ∧ W.Nonempty ∧
    ∀ p ∈ W, ∃ P : Submodule ℂ E, p.1 ∈ P ∧ p.2 ∈ P ∧
      ∃ C : ENNReal, C < ⊤ ∧ ∀ᵐ y ∂complexVolume ↥(Pᗮ),
        HasSmoothPlaneEstimates (sectionMap y.val P.subtypeₗᵢ ⁻¹' D)
          (sectionMap y.val P.subtypeₗᵢ ⁻¹' N) (sectionMap y.val P.subtypeₗᵢ ⁻¹' F) C

variable {D N : Set E} {A : E → E →L[ℂ] E}

/-- Lemma 6.2 without pluripolarity. Let `D` and `N` be open, and let `A` be smooth, nonnegative
and classically closed on `D`. If the smooth estimates `HasSmoothContactEstimates` hold for `D`,
`N` and the ambient region, then the coefficients of the form are integrable on `N ∩ D`, and its
extension by zero is closed on `N` in the sense of distributions. -/
theorem metric_contact (hD : IsOpen D) (hN : IsOpen N) (hA : ContDiffOn ℝ ∞ A D)
    (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v) (hcl : IsClassicallyClosed D A)
    (he : HasSmoothContactEstimates D N (ambientRegion (complexVolume E) D A)) :
    (∀ v w : E, IntegrableOn (fun z => realTwoForm (A z) v w) (N ∩ D) (complexVolume E)) ∧
    IsClosedZeroExtension (complexVolume E) D N A := by
  obtain ⟨F, hF, hFG, W, hW, hne, hplanes⟩ := he
  apply metric_of_plane_estimates hD hN hA.continuousOn hp hF hFG
    (isClosedZeroExtension_ambientRegion (complexVolume E) D A).1 hW hne
  intro p hpW
  obtain ⟨P, hp1, hp2, C, hC, h⟩ := hplanes p hpW
  exact ⟨P, hp1, hp2, metric_plane_estimates hD hA hp hcl hC h⟩

end KahlerExtension
