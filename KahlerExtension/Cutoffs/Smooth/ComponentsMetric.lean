module

public import KahlerExtension.Cutoffs.Smooth.CompletePlateau
public import KahlerExtension.Cutoffs.Smooth.ComponentCover

/-!
# Smooth cutoffs on arbitrary open sets

Lemma 3.1(a). Each connected component carries its own complete
length distance and has a coordinate embedding onto that component.
The sequence is smooth on the whole ambient space.
-/

@[expose] public section

noncomputable section

open Set Metric Topology Filter
open scoped ContDiff

namespace KahlerExtension

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Set E} {A : E → E →L[ℂ] E}

/-- Every connected component of `D` is the image of an open embedding e of a complete metric space
whose distance is the path distance of the form `A`, in the sense of `IsFormDistance e A`. No
distance between distinct components is used. -/
def IsCompleteOnComponents (D : Set E) (A : E → E →L[ℂ] E) : Prop :=
  ∀ x ∈ D, ∃ (M : Type u) (_ : MetricSpace M) (_ : CompleteSpace M) (e : M → E),
    IsOpenEmbedding e ∧ range e = connectedComponentIn D x ∧ IsFormDistance e A

/-- If the complete metric space M carries the path distance of the form and is openly embedded
in E with preconnected image, then the form is complete on the components of that image. Here M
lies in the universe of E. -/
theorem IsFormDistance.isCompleteOnComponents {M : Type u} [MetricSpace M] [CompleteSpace M]
    {e : M → E} (hd : IsFormDistance e A) (he : IsOpenEmbedding e)
    (hc : IsPreconnected (range e)) : IsCompleteOnComponents (range e) A := by
  intro x hx
  exact ⟨M, inferInstance, inferInstance, e, he, (hc.connectedComponentIn hx).symm, hd⟩

/-- A set on whose components the form is complete is open in E. -/
theorem IsCompleteOnComponents.isOpen (h : IsCompleteOnComponents D A) : IsOpen D := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨M, hM, hMc, e, he, heq, hd⟩ := h x hx
  have hxC : x ∈ connectedComponentIn D x := mem_connectedComponentIn hx
  have hxE : x ∈ range e := heq.symm ▸ hxC
  have hsub : range e ⊆ D := heq ▸ connectedComponentIn_subset D x
  exact mem_of_superset (he.isOpen_range.mem_nhds hxE) hsub

/-- A form that is positive on nonzero vectors at each point of D is nonnegative on all vectors
there. -/
theorem formValue_nonneg_of_pos (hp : ∀ z ∈ D, ∀ v : E, v ≠ 0 → 0 < formValue (A z) v) :
    ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v := by
  intro z hz v
  by_cases hv : v = 0
  · subst v
    simp [formValue]
  · exact (hp z hz v hv).le

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

/-- Lemma 3.1(a). If a continuous positive definite form on D is complete on the components of D,
there is a sequence of smooth cutoffs satisfying (3.1) that eventually equals one on each compact
subset of D. -/
theorem IsCompleteOnComponents.hasSmoothCutoffs (h : IsCompleteOnComponents D A)
    (hA : ContinuousOn A D) (hp : ∀ z ∈ D, ∀ v : E, v ≠ 0 → 0 < formValue (A z) v) :
    HasSmoothCutoffs D A := by
  have hD : IsOpen D := h.isOpen
  apply HasSmoothPlateaus.sequence (hD := hD)
  apply hasSmoothPlateaus_of_components hD (formValue_nonneg_of_pos hp)
  intro x hx
  obtain ⟨M, hM, hMc, e, he, heq, hd⟩ := h x hx
  let : MetricSpace M := hM
  let : CompleteSpace M := hMc
  obtain ⟨p, hp0⟩ : x ∈ range e := heq.symm ▸ mem_connectedComponentIn hx
  have hsub : range e ⊆ D := heq ▸ connectedComponentIn_subset D x
  have hAe : ContinuousOn A (range e) := hA.mono hsub
  have hpe : ∀ z ∈ range e, ∀ v : E, v ≠ 0 → 0 < formValue (A z) v := by
    intro z hz v hv
    exact hp z (hsub hz) v hv
  rw [← heq]
  have : Nonempty M := ⟨p⟩
  exact hd.smooth_plateaus he hAe hpe

end KahlerExtension
