module

public import KahlerExtension.Contact.Weights.Window
public import KahlerExtension.Foundations.AffineSection.SupportPull

/-!
# Uniform local bounds after restriction

In the estimate (6.12), the same bounds for the weight and
the Levi form of the cutoff work on every translate.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Set E} {K : ℝ} {U : Set E} {u : E → ℝ} {M : ℝ} {ξ : E → ℝ}

/-- A weight window restricts to every translate y + `P` of a complex subspace, with the same
constants M and K. -/
theorem IsWeightWindow.section (h : IsWeightWindow U u F ξ M K)
    {P : Submodule ℂ E} (y : E) :
    let L := sectionMap y P.subtypeₗᵢ
    IsWeightWindow (L ⁻¹' U) (u ∘ L) (L ⁻¹' F) (ξ ∘ L) M K := by
  obtain ⟨hξ, hξc, hξs, hξ0, hξF, hM, hV, hK, hξupper⟩ := h
  let L := sectionMap y P.subtypeₗᵢ
  let : CompleteSpace P := FiniteDimensional.completeSpace ℂ P
  have hLc : Continuous L := (sectionMap_isometry y P.subtypeₗᵢ).continuous
  have hLd : ContDiff ℝ 2 L := by
    dsimp [L, sectionMap]
    exact contDiff_const.add (P.subtypeₗᵢ.toContinuousLinearMap.restrictScalars ℝ).contDiff
  have hsub : tsupport (ξ ∘ L) ⊆ L ⁻¹' tsupport ξ :=
    tsupport_section_subset y P.subtypeₗᵢ ξ
  have hcomp : HasCompactSupport (ξ ∘ L) :=
    (compact_section_preimage y P.subtypeₗᵢ hξc).of_isClosed_subset (isClosed_tsupport _) hsub
  dsimp only
  change IsWeightWindow (L ⁻¹' U) (u ∘ L) (L ⁻¹' F) (ξ ∘ L) M K
  refine ⟨hξ.comp hLd, hcomp, hsub.trans (preimage_mono hξs), ?_, ?_, hM, ?_, hK, ?_⟩
  · intro z
    exact hξ0 (L z)
  · intro z hz
    exact hξF (L z) hz
  · obtain ⟨V, hVo, hVs, hVu⟩ := hV
    refine ⟨L ⁻¹' V, hVo.preimage hLc, hsub.trans (preimage_mono hVs), ?_⟩
    intro z hz
    exact hVu (L z) hz
  · intro z v
    have he : leviValue (ξ ∘ L) z v = leviValue ξ (L z) (v : E) := by
      simpa [L, sectionMap, Function.comp_def] using
        leviValue_affine y P.subtypeₗᵢ.toContinuousLinearMap z v hξ.contDiffAt
    rw [he]
    exact hξupper (L z) (v : E)

end KahlerExtension
