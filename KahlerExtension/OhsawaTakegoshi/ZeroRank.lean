module

public import KahlerExtension.Foundations.AffineSection.Volume
public import KahlerExtension.Foundations.ExtensionEstimate
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Isometric sections in codimension zero

The zero step of an affine flag for Lemma 2.3. This also implements
the zero-codimension case of Theorem 1.1 in arbitrary unitary coordinates.
-/

public section

noncomputable section

open Set MeasureTheory Module
open scoped ENNReal NNReal

namespace KahlerExtension

variable {E S : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S]

/-- If S and E have the same complex dimension, the extension estimate for the affine section
holds with constant one, for every set D and every weight. -/
theorem hasExtensionEstimate_codim_zero (a : E) (L : S →ₗᵢ[ℂ] E)
    (hd : finrank ℂ S = finrank ℂ E) (D : Set E) (φ : E → EReal) :
    HasExtensionEstimate (complexVolume E) (complexVolume S) D (sectionMap a L) φ 1 := by
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 L.injective
  let e : S ≃ₗᵢ[ℂ] E := LinearIsometryEquiv.ofSurjective L hs
  let τ : S → E := fun z => a + e z
  let τinv : E → S := fun y => e.symm (y - a)
  have hinv (z : S) : τinv (τ z) = z := by simp [τ, τinv]
  have hright (y : E) : τ (τinv y) = y := by simp [τ, τinv]
  have hτ : τ = sectionMap a L := rfl
  have hdiff : Differentiable ℂ τinv := e.symm.differentiable.comp (differentiable_id.sub_const a)
  have hp : MeasurePreserving τ (complexVolume S) (complexVolume E) := complexVolume_preserving a e
  have hemb : MeasurableEmbedding τ := (Homeomorph.addLeft a).measurableEmbedding.comp e.toHomeomorph.measurableEmbedding
  intro f hf hfin
  let F : E → ℂ := f ∘ τinv
  refine ⟨F, ?_, ?_, ?_⟩
  · apply hf.comp hdiff.differentiableOn
    intro y hy
    change sectionMap a L (τinv y) ∈ D
    rw [← hτ, hright]
    exact hy
  · intro z hz
    change f (τinv (sectionMap a L z)) = f z
    rw [← hτ, hinv]
  · have heq := (hp.restrict_preimage_emb hemb D).lintegral_comp_emb hemb
      (fun y => weightedDensity (F y) (φ y))
    have hleft (z : S) : τinv (sectionMap a L z) = z := by rw [← hτ, hinv]
    have heq' : weightedIntegral (complexVolume S) (sectionMap a L ⁻¹' D) f (φ ∘ sectionMap a L) =
        weightedIntegral (complexVolume E) D F φ := by
      simpa [weightedIntegral, hτ, F, Function.comp_def, hleft] using heq
    simp [heq']

end KahlerExtension
