module

public import KahlerExtension.Foundations.Current.Closed
public import KahlerExtension.Ambient.ExtendsPSH

/-!
# The union in Definition 5.1

Both local tests for the form are inherited by the union. For
weights, this file proves only existence on open neighborhoods.
Theorem 1.2 requires the further gluing and pseudoconvexity steps.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Topology Metric

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  {μ : Measure E} {D U : Set E} {A : E → E →L[ℂ] E}

/-- Conditions (1) and (2) on one open set of Definition 5.1. -/
def IsAmbientPatch (μ : Measure E) (D : Set E) (A : E → E →L[ℂ] E) (U : Set E) : Prop :=
  IsOpen U ∧ U ⊆ interior (closure D) ∧ IsClosedZeroExtension μ D U A ∧
    ∀ φ : E → EReal, IsPSHOn φ D →
      ∃ ψ : E → EReal, IsPSHOn ψ U ∧ EqOn ψ φ (U ∩ D)

/-- The ambient domain of Definition 5.1: the union of all sets `U` with `IsAmbientPatch μ D A U`.
Its pseudoconvexity is a theorem and not part of the definition. -/
def ambientRegion (μ : Measure E) (D : Set E) (A : E → E →L[ℂ] E) : Set E :=
  ⋃₀ {U | IsAmbientPatch μ D A U}

/-- Every open set that satisfies the conditions of Definition 5.1 is contained in the ambient
region. -/
theorem IsAmbientPatch.subset (h : IsAmbientPatch μ D A U) : U ⊆ ambientRegion μ D A := by
  exact subset_sUnion_of_mem h

/-- If the form is closed in the sense of distributions on the open set `D`, then `D` itself
satisfies the conditions of Definition 5.1. -/
theorem IsClosedZeroExtension.isAmbientPatch_self (h : IsClosedZeroExtension μ D D A)
    (hD : IsOpen D) :
    IsAmbientPatch μ D A D := by
  refine ⟨hD, interior_maximal subset_closure hD, h, ?_⟩
  intro φ hφ
  exact ⟨φ, hφ, fun _ _ => rfl⟩

/-- The ambient region is open, for every set `D` and every field `A`. -/
theorem isOpen_ambientRegion (μ : Measure E) (D : Set E) (A : E → E →L[ℂ] E) :
    IsOpen (ambientRegion μ D A) := by
  apply isOpen_sUnion
  intro U hU
  exact hU.1

/-- The ambient region is contained in the interior of the closure of `D`. -/
theorem ambientRegion_subset (μ : Measure E) (D : Set E) (A : E → E →L[ℂ] E) :
    ambientRegion μ D A ⊆ interior (closure D) := by
  intro x hx
  obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
  exact hU.2.1 hxU

/-- On the ambient region the coefficients of the form are locally integrable and its extension by
zero is closed in the sense of distributions. No hypothesis on `D` or `A` is needed, since both
conditions are local. -/
theorem isClosedZeroExtension_ambientRegion (μ : Measure E) (D : Set E) (A : E → E →L[ℂ] E) :
    IsClosedZeroExtension μ D (ambientRegion μ D A) A := by
  constructor
  · intro x hx
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
    exact hU.2.2.1.1 x hxU
  · intro x hx
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
    exact hU.2.2.1.2 x hxU

/-- Every point of the ambient region has an open neighborhood `U` in the region on which a given
plurisubharmonic function φ on `D` has a plurisubharmonic extension from `U ∩ D`. The local
extensions are not asserted to agree on overlaps. -/
theorem ambientRegion_locally_extends (μ : Measure E) (A : E → E →L[ℂ] E)
    {φ : E → EReal} (hφ : IsPSHOn φ D) :
    ∀ x ∈ ambientRegion μ D A, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ ambientRegion μ D A ∧
      ∃ ψ : E → EReal, IsPSHOn ψ U ∧ EqOn ψ φ (U ∩ D) := by
  intro x hx
  obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
  obtain ⟨ψ, hψ, heq⟩ := hU.2.2.2 φ hφ
  exact ⟨U, hU.1, hxU, hU.subset, ψ, hψ, heq⟩

end KahlerExtension
