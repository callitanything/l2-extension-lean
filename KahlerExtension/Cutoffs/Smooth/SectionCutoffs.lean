module

public import KahlerExtension.Foundations.AffineSection.SupportPull
public import KahlerExtension.Cutoffs.Smooth.Defs

/-!
# Smooth cutoffs on affine sections

The restriction satisfies the original inequality at each point of
the section. In the application of Proposition 4.1 we can work
directly with these cutoffs on the two-plane.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {S E : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {D : Set E} {A : E → E →L[ℂ] E}

/-- The restriction of a cutoff of index n to an affine section is a cutoff of index n for the
restricted form. -/
theorem IsSmoothCutoff.section {n : ℕ} {χ : E → ℝ}
    (h : IsSmoothCutoff D A n χ) (a : E) (L : S →ₗᵢ[ℂ] E) :
    IsSmoothCutoff (sectionMap a L ⁻¹' D) (sectionForm a L A) n
      (χ ∘ sectionMap a L) := by
  let T := sectionMap a L
  have hT : ContDiff ℝ ∞ T := by
    dsimp [T, sectionMap]
    exact contDiff_const.add (L.toContinuousLinearMap.restrictScalars ℝ).contDiff
  have hs : tsupport (χ ∘ T) ⊆ T ⁻¹' tsupport χ := tsupport_section_subset a L χ
  have hc : HasCompactSupport (χ ∘ T) := by
    exact (compact_section_preimage a L h.2.1).of_isClosed_subset (isClosed_tsupport _) hs
  refine ⟨h.1.comp hT, hc, hs.trans (preimage_mono h.2.2.1), ?_, ?_⟩
  · intro z
    exact h.2.2.2.1 (T z)
  · intro z hz v
    have hmap : HasFDerivAt T (L.toContinuousLinearMap.restrictScalars ℝ) z := by
      dsimp [T, sectionMap]
      exact (L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.const_add a
    have hder := ((h.1.differentiable (by simp) (T z)).hasFDerivAt.comp z hmap).fderiv
    have hdz : dzPart (fderiv ℝ (χ ∘ T) z) v = dzPart (fderiv ℝ χ (T z)) (L v) := by
      rw [hder]
      simp [dzPart, map_smul]
    rw [hdz, sectionForm_apply]
    exact h.2.2.2.2 (T z) hz (L v)

/-- A sequence of smooth cutoffs as in Lemma 3.1(a) restricts to one on every affine section. -/
theorem HasSmoothCutoffs.section (h : HasSmoothCutoffs D A)
    (a : E) (L : S →ₗᵢ[ℂ] E) :
    HasSmoothCutoffs (sectionMap a L ⁻¹' D) (sectionForm a L A) := by
  obtain ⟨χ, hχ, hplateau⟩ := h
  refine ⟨fun n => χ n ∘ sectionMap a L, fun n => (hχ n).section a L, ?_⟩
  intro K hK hKD
  have hmap : Continuous (sectionMap a L) := (sectionMap_isometry a L).continuous
  have himage : IsCompact (sectionMap a L '' K) := hK.image hmap
  have hsub : sectionMap a L '' K ⊆ D := by
    rintro _ ⟨z, hz, rfl⟩
    exact hKD hz
  filter_upwards [hplateau _ himage hsub] with n hn z hz
  exact hn (sectionMap a L z) ⟨z, hz, rfl⟩

end KahlerExtension
