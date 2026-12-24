module

public import KahlerExtension.Foundations.AffineSection.Signed
public import KahlerExtension.Foundations.AffineSection.PullTest
public import KahlerExtension.Foundations.Current.TestIntegrable

/-!
# From closedness on parallel planes to the ambient test

Lemma 6.2. Only differentiation parallel to the planes occurs.
The volume on the translating space is the orthogonal complement
volume of formula (6.8).
-/

public section

noncomputable section

open Set MeasureTheory Topology
open scoped InnerProductSpace ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D N : Set E} {A : E → E →L[ℂ] E} {P : Submodule ℂ E}
  {f : E → ℝ}

/-- Let the coefficients of `A` be integrable on `N` ∩ `D`, and let f be a smooth function with
compact support in `N`. Suppose that for almost every translate `y + P` the restricted form
satisfies all closedness tests with smooth functions compactly supported in the section of `N`. Then
the ambient closedness test of `A` with f vanishes on every triple of vectors in `P`. -/
theorem exteriorTest_eq_zero_of_slices (hD : MeasurableSet D)
    (hi : ∀ v w : E, IntegrableOn (fun z => realTwoForm (A z) v w) (N ∩ D) (complexVolume E))
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ht : tsupport f ⊆ N)
    (v w t : P)
    (hs : ∀ᵐ y ∂complexVolume ↥(Pᗮ),
      ∀ g : P → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ sectionMap y.val P.subtypeₗᵢ ⁻¹' N →
      exteriorTest (complexVolume ↥P) (sectionMap y.val P.subtypeₗᵢ ⁻¹' D)
        (sectionForm y.val P.subtypeₗᵢ A) g v w t = 0) :
    exteriorTest (complexVolume E) D A f (v : E) (w : E) (t : E) = 0 := by
  have hint := cyclicValue_integrable (hf.of_le (by simp)) hc ht hi (v : E) (w : E) (t : E)
  change (∫ z in D, cyclicValue (fderiv ℝ f z) (A z) (v : E) (w : E) (t : E)
    ∂complexVolume E) = 0
  rw [integral_slices P hD hint]
  apply integral_eq_zero_of_ae
  filter_upwards [hs] with y hy
  have hp := sectionMap_test (y : E) P.subtypeₗᵢ hf hc ht
  have hz := hy (f ∘ sectionMap (y : E) P.subtypeₗᵢ) hp.1 hp.2.1 hp.2.2
  change (∫ x in sectionMap (y : E) P.subtypeₗᵢ ⁻¹' D,
    cyclicValue (fderiv ℝ (f ∘ sectionMap (y : E) P.subtypeₗᵢ) x)
      (sectionForm (y : E) P.subtypeₗᵢ A x) v w t ∂complexVolume ↥P) = 0 at hz
  convert hz using 1
  apply integral_congr_ae
  filter_upwards with x
  exact (cyclicValue_section (y : E) P.subtypeₗᵢ A (hf.differentiable (by simp)) x v w t).symm

end KahlerExtension
