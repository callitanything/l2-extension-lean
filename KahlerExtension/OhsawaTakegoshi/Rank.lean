module

public import KahlerExtension.Foundations.AffineSection.Affine
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# One step in a flag of affine sections

A proper complex subspace lies in a hyperplane. This gives the
geometric induction step for an estimate depending only on
codimension and diameter in Lemma 2.3.
-/

public section

noncomputable section

open Set Module
open scoped InnerProductSpace

namespace KahlerExtension

variable {E S : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]

/-- An affine isometric section z ↦ a + L z between spaces of equal complex dimension is
surjective. -/
theorem sectionMap_surjective (a : E) (L : S →ₗᵢ[ℂ] E)
    (hd : finrank ℂ S = finrank ℂ E) :
    Function.Surjective (sectionMap a L) := by
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 L.injective
  intro y
  obtain ⟨z, hz⟩ := hs (y - a)
  refine ⟨z, ?_⟩
  simp [sectionMap, hz]

/-- If dim S < dim E, the affine section z ↦ a + L z factors through a hyperplane. There are a
subspace W of codimension one and a linear isometry i : S → W with a + L z = a + i z. -/
theorem section_factor_hyperplane (a : E) (L : S →ₗᵢ[ℂ] E)
    (hd : finrank ℂ S < finrank ℂ E) :
    ∃ W : Submodule ℂ E, finrank ℂ W + 1 = finrank ℂ E ∧
      ∃ i : S →ₗᵢ[ℂ] W, sectionMap a L =
        sectionMap a W.subtypeₗᵢ ∘ sectionMap (0 : W) i := by
  let R : Submodule ℂ E := L.toLinearMap.range
  have hrank : finrank ℂ R = finrank ℂ S := LinearMap.finrank_range_of_inj L.injective
  have hproper : R ≠ ⊤ := by
    intro heq
    have h := hrank
    rw [heq, finrank_top] at h
    omega
  have hortho : Rᗮ ≠ ⊥ := by
    intro hz
    exact hproper ((Submodule.orthogonal_eq_bot_iff).1 hz)
  obtain ⟨v, hvR, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hortho
  let W : Submodule ℂ E := (ℂ ∙ v)ᗮ
  have hRW : R ≤ W := by
    apply (Submodule.le_orthogonal_orthogonal R).trans
    apply Submodule.orthogonal_le
    exact Submodule.span_le.mpr (singleton_subset_iff.mpr hvR)
  have hdim : finrank ℂ W + 1 = finrank ℂ E := by
    have h := (ℂ ∙ v).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hv0] at h
    dsimp [W]
    omega
  let i : S →ₗᵢ[ℂ] W :=
    { L.toLinearMap.codRestrict W (fun z => hRW ⟨z, rfl⟩) with
      norm_map' := fun z => L.norm_map z }
  refine ⟨W, hdim, i, ?_⟩
  funext z
  simp only [Function.comp_apply, sectionMap, zero_add]
  rfl

end KahlerExtension
