module

public import KahlerExtension.Foundations.AffineSection.PullTest
public import KahlerExtension.Foundations.Current.ClassicalForm

/-!
# Closedness of the metric on each affine section

The special case of Lemma 6.1 used in Lemma 6.2 starts with the
restriction of the original metric. Closedness follows by testing the
three constant directions tangent to the affine section.
-/

public section

noncomputable section

open Set MeasureTheory Topology
open scoped ContDiff

namespace KahlerExtension

variable {S E : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {D : Set E} {A : E → E →L[ℂ] E}

/-- The restriction of a closed form to an affine section is closed on the section of `D`. The field
`A` is assumed to be continuously differentiable on the open set `D`. -/
theorem IsClassicallyClosed.section (h : IsClassicallyClosed D A)
    (hD : IsOpen D) (hA : ContDiffOn ℝ 1 A D) (a : E) (L : S →ₗᵢ[ℂ] E) :
    IsClassicallyClosed (sectionMap a L ⁻¹' D) (sectionForm a L A) := by
  intro z hz v w t
  have hmap : HasFDerivAt (sectionMap a L) (L.toContinuousLinearMap.restrictScalars ℝ) z := by
    change HasFDerivAt (fun z => a + L z) (L.toContinuousLinearMap.restrictScalars ℝ) z
    exact (L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.const_add a
  have hder (u q r : S) :
      fderiv ℝ (fun z => realTwoForm (sectionForm a L A z) q r) z u =
        fderiv ℝ (fun y => realTwoForm (A y) (L q) (L r)) (sectionMap a L z) (L u) := by
    have hd : DifferentiableAt ℝ (fun y => realTwoForm (A y) (L q) (L r)) (sectionMap a L z) :=
      ((realTwoForm_contDiffOn hA (L q) (L r)).differentiableOn (by simp) _ hz).differentiableAt (hD.mem_nhds hz)
    have he : (fun z => realTwoForm (sectionForm a L A z) q r) =
        (fun y => realTwoForm (A y) (L q) (L r)) ∘ sectionMap a L := by
      funext z
      exact realTwoForm_section a L A z q r
    rw [he, (hd.hasFDerivAt.comp z hmap).fderiv]
    rfl
  rw [hder, hder, hder]
  exact h (sectionMap a L z) hz (L v) (L w) (L t)

/-- If `A` is `n` times continuously differentiable on `D`, then its restriction to an affine
section is `n` times continuously differentiable on the section of `D`. -/
theorem sectionForm_contDiffOn {n : WithTop ℕ∞} (hA : ContDiffOn ℝ n A D)
    (a : E) (L : S →ₗᵢ[ℂ] E) :
    ContDiffOn ℝ n (sectionForm a L A) (sectionMap a L ⁻¹' D) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  let T := L.toContinuousLinearMap
  have hmap : ContDiff ℝ n (sectionMap a L) := by
    change ContDiff ℝ n (fun z => a + L z)
    exact contDiff_const.add ((L.toContinuousLinearMap.restrictScalars ℝ).contDiff)
  have hh : ContDiffOn ℝ n (fun z => A (sectionMap a L z)) (sectionMap a L ⁻¹' D) :=
    hA.comp hmap.contDiffOn (fun _ hz => hz)
  let C : (E →L[ℂ] E) →L[ℂ] (S →L[ℂ] S) :=
    ((ContinuousLinearMap.compL ℂ S E S) T.adjoint).comp
      ((ContinuousLinearMap.compL ℂ S E E).flip T)
  have hc : ContDiffOn ℝ n (fun z => C (A (sectionMap a L z))) (sectionMap a L ⁻¹' D) :=
    (C.restrictScalars ℝ).contDiff.comp_contDiffOn hh
  exact hc

end KahlerExtension
