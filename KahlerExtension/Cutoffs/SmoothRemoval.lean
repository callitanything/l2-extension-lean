module

public import KahlerExtension.Cutoffs.Smooth.WeakSmooth
public import KahlerExtension.Cutoffs.LocalRemoval
public import KahlerExtension.Cutoffs.LocalExtension

/-!
# Local removal on the ambient domain

To prove Lemmas 5.2 and 5.3, apply the smooth cutoffs before
gluing the extensions. The local trace condition and density imply
nullity without a pluripolarity argument.
-/

public section

noncomputable section

open Set MeasureTheory Topology Filter
open scoped ENNReal

namespace KahlerExtension

section Cutoffs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  {μ : Measure E} {D G : Set E} {A : E → E →L[ℂ] E} [FiniteDimensional ℂ E] [BorelSpace E]
  [μ.IsAddHaarMeasure]

/-- Given cutoffs as in Lemma 3.1(a) for a continuous nonnegative form on the open set D, and
finite trace mass near each point of G ∩ closure D, both local conclusions of Lemma 3.1(b) hold
at the points of G ∩ closure D. -/
theorem HasSmoothCutoffs.local_removal (h : HasSmoothCutoffs D A) (hD : IsOpen D)
    (hA : ContinuousOn A D) (hp : ∀ x ∈ D, ∀ v, 0 ≤ formValue (A x) v)
    {m : ℕ} {b : OrthonormalBasis (Fin m) ℂ E} (hm : HasLocalTraceMass μ D G b A) :
    HasLocalL2Removal μ D G := by
  apply local_removal_of_cutoffs hD
  intro x hx
  obtain ⟨B, hB, hxB, hmass⟩ := hm x hx
  exact ⟨B, hB.mem_nhds hxB, h.small hD hB b hA hp hmass⟩

end Cutoffs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [SecondCountableTopology E] [MeasurableSpace E] {μ : Measure E}
  [μ.IsOpenPosMeasure] {D G : Set E}

/-- If local L² removal holds for D and an open set G contained in the closure of D, then G \ D
is a null set. -/
theorem HasLocalL2Removal.null_complement (h : HasLocalL2Removal μ D G)
    (hG : IsOpen G) (hGD : G ⊆ closure D) : μ (G \ D) = 0 := by
  have hloc : ∀ x ∈ G ∩ closure D, ∃ U, IsOpen U ∧ x ∈ U ∧ μ (U \ D) = 0 := by
    intro x hx
    obtain ⟨U, hU, hxU, hsub, hnull, hext⟩ := h x hx univ Filter.univ_mem
    exact ⟨U, hU, hxU, hnull⟩
  have hnull := (open_and_null_of_locally_null hG hloc).2
  have heq : G ∩ closure D = G := inter_eq_left.mpr hGD
  simpa [heq] using hnull

end KahlerExtension
