module

public import KahlerExtension.Foundations.AffineSection.OrthProduct

/-!
# Bounded set of relevant translates

For Lemma 6.3 it suffices to integrate a fixed additive error over
a compact set containing every translate that meets the smaller ball.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Set E}

/-- For a bounded set `N` and a complex subspace `P` there is a compact set `Y` in the orthogonal
complement of `P` such that `y + P` does not meet `N` for any `y` outside `Y`. -/
theorem compact_translates (P : Submodule ℂ E) (hN : Bornology.IsBounded N) :
    ∃ Y : Set (Pᗮ : Submodule ℂ E), IsCompact Y ∧ ∀ y ∉ Y, ∀ z : P,
      sectionMap y.val P.subtypeₗᵢ z ∉ N := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let Q : Submodule ℂ E := Pᗮ
  let Y : Set Q := Q.orthogonalProjectionOnto '' closure N
  have hY : IsCompact Y := hN.isCompact_closure.image Q.orthogonalProjectionOnto.continuous
  refine ⟨Y, hY, ?_⟩
  intro y hy z hz
  apply hy
  refine ⟨sectionMap y.val P.subtypeₗᵢ z, subset_closure hz, ?_⟩
  change Q.orthogonalProjectionOnto ((y : E) + (z : E)) = y
  rw [map_add, Q.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hzQ : (z : E) ∈ Qᗮ := P.le_orthogonal_orthogonal z.property
  rw [Q.orthogonalProjectionOnto_apply_of_mem_orthogonal hzQ, add_zero]

end KahlerExtension
