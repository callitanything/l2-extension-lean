module

public import KahlerExtension.Foundations.Pluripolar.NullPole
public import KahlerExtension.Foundations.AffineSection.OrthProduct
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Poles on almost every translate

In Lemma 6.1 the null set of translates may depend on the plane.
The statement includes the zero-dimensional orthogonal complement.
-/

public section

noncomputable section

open Set MeasureTheory Topology Filter
open scoped InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {S : Set E}

/-- Let `S` be pluripolar and let `P` be a complex subspace. For almost every `y` in the orthogonal
complement of `P`, the section of `S` by `y + P` is pluripolar in `P`. -/
theorem IsPluripolar.section (h : IsPluripolar S) (P : Submodule ℂ E) :
    ∀ᵐ y ∂complexVolume ↥(Pᗮ),
      IsPluripolar (sectionMap y.val P.subtypeₗᵢ ⁻¹' S) := by
  obtain ⟨ψ, hψ, hfinite, hpole⟩ := h
  have hae := hψ.ae_ne_bot_univ (complexVolume E) hfinite
  have hprod := (orthogonal_sum_preserving P).quasiMeasurePreserving.ae hae
  have hsections := Measure.ae_ae_of_ae_prod hprod
  filter_upwards [hsections] with y hy
  obtain ⟨z, hz⟩ := hy.exists
  refine ⟨ψ ∘ sectionMap y.val P.subtypeₗᵢ, ?_, ?_, ?_⟩
  · have hh := hψ.affine y.val P.subtypeₗᵢ.toContinuousLinearMap
    simpa [sectionMap, Function.comp_def] using hh
  · refine ⟨z, ?_⟩
    simpa [sectionMap, Function.comp_def] using hz
  · intro z hz
    exact hpole _ hz

end KahlerExtension
