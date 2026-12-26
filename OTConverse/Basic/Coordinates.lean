module

public import OTConverse.Basic.Properties
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Affine sections in orthonormal coordinates

The parametrizations in Definitions 1.1 and 1.2 cover exactly the nonempty
complex affine subspaces of the specified dimension. The model space can
be the direction subspace itself or any complex inner product space of the
same finite dimension. The measure is complexVolume on that model space.
-/

public section

noncomputable section

open Set Metric Module KahlerExtension
open scoped NNReal

namespace OTConverse

variable {E S : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- Every section map has an affine image, with the dimension of its model. -/
theorem affine_range (a : E) (L : S →ₗᵢ[ℂ] E) :
    ∃ H : AffineSubspace ℂ E, range (sectionMap a L) = (H : Set E) ∧
      finrank ℂ H.direction = finrank ℂ S := by
  refine ⟨AffineSubspace.mk' a L.toLinearMap.range, ?_, ?_⟩
  · ext x
    rw [SetLike.mem_coe, AffineSubspace.mem_mk']
    change (∃ y, a + L y = x) ↔ ∃ y, L y = x - a
    simp only [eq_sub_iff_add_eq, add_comm]
  · rw [AffineSubspace.direction_mk']
    exact LinearMap.finrank_range_of_inj L.injective

/-- A nonempty affine subspace is the range of a section map based at any
chosen point, with any model of the right dimension. -/
theorem exists_sectionMap [FiniteDimensional ℂ E] [FiniteDimensional ℂ S]
    {H : AffineSubspace ℂ E} {a : E} (ha : a ∈ H)
    (hd : finrank ℂ S = finrank ℂ H.direction) :
    ∃ L : S →ₗᵢ[ℂ] E, range (sectionMap a L) = (H : Set E) := by
  let e : S ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ H.direction)) := by
    rw [← hd]
    exact (stdOrthonormalBasis ℂ S).repr
  let q := e.trans (stdOrthonormalBasis ℂ H.direction).repr.symm
  refine ⟨H.direction.subtypeₗᵢ.comp q.toLinearIsometry, ?_⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change a + (q y : E) ∈ H
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction (q y).property ha
  · intro hx
    let v : H.direction := ⟨x - a, AffineSubspace.vsub_mem_direction hx ha⟩
    obtain ⟨y, hy⟩ := q.surjective v
    refine ⟨y, ?_⟩
    change a + (q y : E) = x
    rw [hy]
    exact add_sub_cancel _ _

/-- A complex line can always be parametrized by the complex numbers. -/
theorem exists_line_sectionMap [FiniteDimensional ℂ E]
    {H : AffineSubspace ℂ E} {a : E} (ha : a ∈ H) (hd : finrank ℂ H.direction = 1) :
    ∃ L : ℂ →ₗᵢ[ℂ] E, range (sectionMap a L) = (H : Set E) := by
  exact exists_sectionMap ha ((finrank_self ℂ).trans hd.symm)

/-- Apply the estimate of Definition 1.1 to an affine subspace meeting
the domain, using its direction space with its own Euclidean volume. -/
theorem HasOTAt.affine [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    {cost : ℕ → ℝ → ℝ≥0} {D : Set E} {φ : E → EReal} (h : HasOTAt cost D φ)
    {H : AffineSubspace ℂ E} {k : ℕ} (hk : 0 < k)
    (hd : finrank ℂ H.direction + k = finrank ℂ E)
    {a : E} (ha : a ∈ H) (haD : a ∈ D) :
    range (sectionMap a H.direction.subtypeₗᵢ) = (H : Set E) ∧
      HasExtensionEstimate (complexVolume E) (complexVolume H.direction) D
        (sectionMap a H.direction.subtypeₗᵢ) φ (cost k (diam D)) := by
  constructor
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      change a + (y : E) ∈ H
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction y.property ha
    · intro hx
      refine ⟨⟨x - a, AffineSubspace.vsub_mem_direction hx ha⟩, ?_⟩
      change a + (x - a) = x
      abel
  · apply h k hk hd
    exact ⟨0, by simpa [sectionMap] using haD⟩

end OTConverse
