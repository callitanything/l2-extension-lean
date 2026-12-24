module

public import KahlerExtension.Cutoffs.Smooth.Combine
public import KahlerExtension.Cutoffs.Smooth.Exhaust
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Assembly over the components of an open set

For Lemma 3.1(a), compactness allows a finite union at each step.
There is no need for a choice of centers varying continuously across
components.
-/

public section

noncomputable section

open Set Topology Filter

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {D : Set E} {A : E → E →L[ℂ] E}

/-- Let the form be nonnegative on the open set D. If every connected component of D has smooth
cutoffs with prescribed compact plateau, so does D. -/
theorem hasSmoothPlateaus_of_components (hD : IsOpen D)
    (hp : ∀ x ∈ D, ∀ v, 0 ≤ formValue (A x) v)
    (h : ∀ x ∈ D, HasSmoothPlateaus (connectedComponentIn D x) A) :
    HasSmoothPlateaus D A := by
  classical
  intro n K hK hKD
  let C : K → Set E := fun x => connectedComponentIn D x
  have hCopen (x : K) : IsOpen (C x) := hD.connectedComponentIn
  have hCsub (x : K) : C x ⊆ D := connectedComponentIn_subset D x
  have hCmem (x : K) : (x : E) ∈ C x := mem_connectedComponentIn (hKD x.2)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover C hCopen (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hCmem ⟨x, hx⟩⟩)
  have hfin : ∀ t : Finset K, HasSmoothPlateaus (⋃ i ∈ t, C i) A := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hasSmoothPlateaus_empty (E := E) A
    | @insert i t hi ih =>
      have hopen : IsOpen (⋃ j ∈ t, C j) := isOpen_iUnion fun j => isOpen_iUnion fun _ => hCopen j
      have hunion : (⋃ j ∈ insert i t, C j) = C i ∪ (⋃ j ∈ t, C j) := by
        ext z
        simp only [mem_iUnion, Finset.mem_insert, mem_union, exists_prop]
        aesop
      by_cases hd : Disjoint (C i) (⋃ j ∈ t, C j)
      · have hh := (h i (hKD i.2)).union ih (hCopen i) hopen hd
        rw [hunion]
        exact hh
      · have hsubset : C i ⊆ ⋃ j ∈ t, C j := by
          obtain ⟨z, hz1, hz2⟩ := Set.not_disjoint_iff.mp hd
          obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hz2
          have heq : C i = C j := by
            calc
              _ = connectedComponentIn D z := connectedComponentIn_eq hz1
              _ = _ := (connectedComponentIn_eq hzj).symm
          rw [heq]
          exact subset_iUnion_of_subset j (subset_iUnion_of_subset hj (Subset.refl _))
        have heq : (⋃ j ∈ insert i t, C j) = ⋃ j ∈ t, C j := by
          ext z
          simp only [mem_iUnion, Finset.mem_insert, exists_prop]
          constructor
          · rintro ⟨j, hj, hz⟩
            rcases hj with rfl | hj
            · obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.mp (hsubset hz)
              exact ⟨k, hk, hzk⟩
            · exact ⟨j, hj, hz⟩
          · rintro ⟨j, hj, hz⟩
            exact ⟨j, Or.inr hj, hz⟩
        rw [heq]
        exact ih
  have hsub : (⋃ i ∈ t, C i) ⊆ D := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
    exact hCsub i hx
  obtain ⟨χ, hχ, hχ1⟩ := hfin t n K hK ht
  exact ⟨χ, hχ.mono hsub hp, hχ1⟩

end KahlerExtension
