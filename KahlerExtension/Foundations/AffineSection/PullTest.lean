module

public import KahlerExtension.Foundations.Current.TestValue
public import KahlerExtension.Foundations.AffineSection.Affine
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Pulling back a scalar test and a two-form

Lemma 6.2. The cyclic testing integrand on the slice is the
ambient integrand in the three corresponding constant directions.
-/

public section

noncomputable section

open Set MeasureTheory Topology
open scoped ContDiff

namespace KahlerExtension

variable {S E : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {f : E → ℝ}

/-- The real two-form of the restricted operator is the pullback of the real two-form of `A` under
the parametrization of the affine section. -/
theorem realTwoForm_section (a : E) (L : S →ₗᵢ[ℂ] E) (A : E → E →L[ℂ] E) (z v w : S) :
    realTwoForm (sectionForm a L A z) v w =
      realTwoForm (A (sectionMap a L z)) (L v) (L w) := by
  rw [realTwoForm_polarization, realTwoForm_polarization,
    sectionForm_apply, sectionForm_apply]
  simp [map_add, map_sub, map_smul]

/-- The integrand of the closedness test on an affine section, for the restriction of a
differentiable function f and the restricted form, is the ambient integrand at the image point in
the three image directions. -/
theorem cyclicValue_section (a : E) (L : S →ₗᵢ[ℂ] E) (A : E → E →L[ℂ] E)
    (hf : Differentiable ℝ f) (z v w t : S) :
    cyclicValue (fderiv ℝ (f ∘ sectionMap a L) z) (sectionForm a L A z) v w t =
      cyclicValue (fderiv ℝ f (sectionMap a L z)) (A (sectionMap a L z)) (L v) (L w) (L t) := by
  have hmap : HasFDerivAt (sectionMap a L) (L.toContinuousLinearMap.restrictScalars ℝ) z := by
    change HasFDerivAt (fun z => a + L z) (L.toContinuousLinearMap.restrictScalars ℝ) z
    exact (L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.const_add a
  have heq : fderiv ℝ (f ∘ sectionMap a L) z =
      (fderiv ℝ f (sectionMap a L z)).comp (L.toContinuousLinearMap.restrictScalars ℝ) :=
    ((hf (sectionMap a L z)).hasFDerivAt.comp z hmap).fderiv
  simp [cyclicValue, heq, realTwoForm_section]

omit [FiniteDimensional ℂ E] in
/-- If f is a smooth function with compact support in `N`, then its restriction to an affine section
is smooth with compact support in the section of `N`. -/
theorem sectionMap_test (a : E) (L : S →ₗᵢ[ℂ] E) {N : Set E}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ht : tsupport f ⊆ N) :
    ContDiff ℝ ∞ (f ∘ sectionMap a L) ∧ HasCompactSupport (f ∘ sectionMap a L) ∧
      tsupport (f ∘ sectionMap a L) ⊆ sectionMap a L ⁻¹' N := by
  let : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  have hm : Continuous (sectionMap a L) := (sectionMap_isometry a L).continuous
  have hd : ContDiff ℝ ∞ (sectionMap a L) := by
    have hL := (L.toContinuousLinearMap.restrictScalars ℝ).contDiff (n := ∞)
    change ContDiff ℝ ∞ (fun z => a + L z)
    exact contDiff_const.add hL
  have hs : tsupport (f ∘ sectionMap a L) ⊆ sectionMap a L ⁻¹' tsupport f :=
    tsupport_comp_subset_preimage f hm
  have hcompact : IsCompact (sectionMap a L ⁻¹' tsupport f) :=
    (sectionMap_isometry a L).isClosedEmbedding.isProperMap.isCompact_preimage hc
  refine ⟨hf.comp hd, hcompact.of_isClosed_subset (isClosed_tsupport _) hs, ?_⟩
  exact hs.trans (preimage_mono ht)

end KahlerExtension
