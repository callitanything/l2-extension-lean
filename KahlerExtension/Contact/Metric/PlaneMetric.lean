module

public import KahlerExtension.Contact.Metric.PlaneMass
public import KahlerExtension.Contact.Metric.PlaneClosed
public import KahlerExtension.Foundations.Current.OpenTest

/-!
# Integrable coefficients and closedness at a contact point

Lemma 6.2 from the two instances of Lemma 6.1 needed for the metric.
The open set consists of ordered pairs of tangent vectors lying in
the admissible planes. No exceptional set is shared across different
planes. Pluripolarity is a separate conclusion.
-/

public section

noncomputable section

open Set MeasureTheory Topology
open scoped InnerProductSpace

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {D N G F : Set E} {A : E → E →L[ℂ] E}
  {W : Set (E × E)}

/-- Let `D` and `N` be open, let `A` be continuous and nonnegative on `D` with coefficients
locally integrable on a set `G`, and let `F ⊆ G` be compact. Suppose that every pair of vectors in
a nonempty open set `W` lies in a complex subspace with the mass bound and the closedness on
almost all translates. Then the coefficients are integrable on `N ∩ D`, and the extension of the
form by zero is closed on `N` in the sense of distributions. The constants and the exceptional
translates may depend on the subspace. -/
theorem metric_of_plane_estimates (hD : IsOpen D) (hN : IsOpen N) (hA : ContinuousOn A D)
    (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v)
    (hF : IsCompact F) (hs : F ⊆ G)
    (hi : HasLocalCoefficients (complexVolume E) D G A)
    (ho : IsOpen W) (hne : W.Nonempty)
    (hP : ∀ p ∈ W, ∃ P : Submodule ℂ E, p.1 ∈ P ∧ p.2 ∈ P ∧
      HasPlaneMassBound D N F A P ∧ HasPlaneClosedness D N A P) :
    (∀ v w : E, IntegrableOn (fun z => realTwoForm (A z) v w) (N ∩ D) (complexVolume E)) ∧
    IsClosedZeroExtension (complexVolume E) D N A := by
  have hdiag : ∀ p ∈ W, IntegrableOn (fun z => formValue (A z) p.1)
      (N ∩ D) (complexVolume E) := by
    intro p hpW
    obtain ⟨P, hp1, hp2, hm, hclosed⟩ := hP p hpW
    exact integrableOn_of_planeTrace hD hN hA hp (hm.finite hD hN hA hF hs hi) hp1
  have hproj : ∀ v ∈ Prod.fst '' W, IntegrableOn (fun z => formValue (A z) v)
      (N ∩ D) (complexVolume E) := by
    rintro v ⟨p, hpW, rfl⟩
    exact hdiag p hpW
  have hcoef : ∀ v w : E, IntegrableOn (fun z => realTwoForm (A z) v w)
      (N ∩ D) (complexVolume E) :=
    integrable_realTwoForm_of_open (isOpenMap_fst W ho) (hne.image Prod.fst) hproj
  refine ⟨hcoef, closed_of_open_tests hN ho hne hdiag ?_⟩
  intro f hf hc ht p hpW
  obtain ⟨P, hp1, hp2, hm, hclosed⟩ := hP p hpW
  exact hclosed.test hD hN hA hcoef (hm.finite hD hN hA hF hs hi) hf hc ht hp1 hp2

end KahlerExtension
