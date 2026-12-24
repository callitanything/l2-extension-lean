module

public import KahlerExtension.Foundations.AffineSection.Restriction
public import KahlerExtension.Foundations.Levi.LocalLevi

/-!
# Supports after affine restriction

For Lemma 6.1 the support of a plane test and the support of its
derivative are both contained in the pullbacks of the original
supports. In particular no new transition set is needed.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- The closed support of the restriction of θ to an affine section lies in the preimage of the
closed support of θ. -/
theorem tsupport_section_subset (a : E) (L : S →ₗᵢ[ℂ] E) (θ : E → ℝ) :
    tsupport (θ ∘ sectionMap a L) ⊆ sectionMap a L ⁻¹' tsupport θ := by
  exact tsupport_comp_subset_preimage θ (sectionMap_isometry a L).continuous

/-- For a differentiable function θ, the closed support of the derivative of its restriction to an
affine section lies in the preimage of the closed support of the derivative of θ. -/
theorem tsupport_section_fderiv (a : E) (L : S →ₗᵢ[ℂ] E)
    {θ : E → ℝ} (hθ : Differentiable ℝ θ) :
    tsupport (fderiv ℝ (θ ∘ sectionMap a L)) ⊆
      sectionMap a L ⁻¹' tsupport (fderiv ℝ θ) := by
  rw [tsupport]
  apply closure_minimal
  · intro x hx
    change sectionMap a L x ∈ tsupport (fderiv ℝ θ)
    by_contra hn
    have hzero : fderiv ℝ θ (sectionMap a L x) = 0 := image_eq_zero_of_notMem_tsupport hn
    have hmap : HasFDerivAt (sectionMap a L) (L.toContinuousLinearMap.restrictScalars ℝ) x := by
      change HasFDerivAt (fun x => a + L x) (L.toContinuousLinearMap.restrictScalars ℝ) x
      exact (L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.const_add a
    have heq := ((hθ (sectionMap a L x)).hasFDerivAt.comp x hmap).fderiv
    rw [hzero] at heq
    apply hx
    simpa using heq
  · exact (isClosed_tsupport _).preimage (sectionMap_isometry a L).continuous

/-- The preimage of a compact set under the parametrization of an affine section is compact. The
parametrizing space is assumed to be complete. -/
theorem compact_section_preimage (a : E) (L : S →ₗᵢ[ℂ] E) [CompleteSpace S]
    {K : Set E} (hK : IsCompact K) :
    IsCompact (sectionMap a L ⁻¹' K) := by
  exact (sectionMap_isometry a L).isClosedEmbedding.isProperMap.isCompact_preimage hK

end KahlerExtension
