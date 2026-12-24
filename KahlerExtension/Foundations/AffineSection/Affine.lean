module

public import KahlerExtension.Foundations.Current.Form
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Intrinsic geometry of an affine section

For Lemma 3.1(b) of the manuscript, restrict the quadratic form to a
translated complex linear isometry. The sublevels stay compact. This
restriction precedes all almost-everywhere arguments.
-/

@[expose] public section

noncomputable section

open Set Topology Metric

namespace KahlerExtension

variable {S E : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {D : Set E}
  {A : E → E →L[ℂ] E} {ρ : E → ℝ}

/-- The ordinary affine parametrization in unitary coordinates. -/
def sectionMap (a : E) (L : S →ₗᵢ[ℂ] E) (z : S) : E := a + L z

/-- The Hermitian operator in the coordinates of the affine section. -/
def sectionForm (a : E) (L : S →ₗᵢ[ℂ] E) (A : E → E →L[ℂ] E) (z : S) :
    S →L[ℂ] S :=
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  letI : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  let T := L.toContinuousLinearMap
  T.adjoint.comp ((A (sectionMap a L z)).comp T)

omit [FiniteDimensional ℂ S] [FiniteDimensional ℂ E] in
/-- The parametrization `z ↦ a + L z` of an affine section by a linear isometry `L` is an
isometry. -/
theorem sectionMap_isometry (a : E) (L : S →ₗᵢ[ℂ] E) : Isometry (sectionMap a L) := by
  intro x y
  simp [sectionMap]

/-- The quadratic form of the restricted operator at `z` in the direction `v` is the quadratic form
of `A` at the point `a + L z` in the direction `L v`. -/
theorem sectionForm_apply (a : E) (L : S →ₗᵢ[ℂ] E) (A : E → E →L[ℂ] E) (z v : S) :
    formValue (sectionForm a L A z) v = formValue (A (sectionMap a L z)) (L v) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  simp [sectionForm, formValue, ContinuousLinearMap.adjoint_inner_right]

/-- If the operator field `A` is continuous on `D`, then its restriction to the affine section is
continuous on the part of the section that is mapped into `D`. -/
theorem sectionForm_continuousOn (hA : ContinuousOn A D) (a : E) (L : S →ₗᵢ[ℂ] E) :
    ContinuousOn (sectionForm a L A) (sectionMap a L ⁻¹' D) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  have hm : Continuous (sectionMap a L) := (sectionMap_isometry a L).continuous
  have hh : ContinuousOn (fun z => A (sectionMap a L z)) (sectionMap a L ⁻¹' D) :=
    hA.comp hm.continuousOn (fun _ hz => hz)
  change ContinuousOn (fun z => L.toContinuousLinearMap.adjoint.comp
    ((A (sectionMap a L z)).comp L.toContinuousLinearMap)) _
  exact continuousOn_const.clm_comp (hh.clm_comp continuousOn_const)

omit [FiniteDimensional ℂ E] in
/-- If the sublevel set {ρ ≤ R} in `D` is compact, then the corresponding sublevel set of the
restriction of ρ to an affine section is compact. -/
theorem compact_sublevel_section {R : ℝ} (hc : IsCompact (D ∩ {z | ρ z ≤ R}))
    (a : E) (L : S →ₗᵢ[ℂ] E) :
    IsCompact ((sectionMap a L ⁻¹' D) ∩ {z | (ρ ∘ sectionMap a L) z ≤ R}) := by
  let : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  have h := (sectionMap_isometry a L).isClosedEmbedding.isProperMap.isCompact_preimage hc
  simpa [Set.preimage_inter, Function.comp_def] using h

end KahlerExtension
