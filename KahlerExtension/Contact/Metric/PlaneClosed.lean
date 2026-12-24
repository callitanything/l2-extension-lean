module

public import KahlerExtension.Foundations.AffineSection.Test
public import KahlerExtension.Foundations.AffineSection.Mass
public import KahlerExtension.Foundations.AffineSection.PlaneTrace

/-!
# Closedness on almost every translate

Lemma 6.1(b) is used only for the restricted field and translates
with finite trace mass. Almost everywhere finiteness will follow
after the integrated mass estimate.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Topology
open scoped InnerProductSpace ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D N : Set E} {A : E → E →L[ℂ] E} {P : Submodule ℂ E}

/-- For almost every y in the orthogonal complement of `P` such that the trace of the form `A` along
`P` has finite integral over the slice of `N ∩ D` by y + `P`, the restriction of `A` to this slice,
extended by zero outside `D`, is closed on the slice of `N` in the sense of distributions.
Closedness is tested on smooth functions with compact support in the slice of `N`. -/
def HasPlaneClosedness (D N : Set E) (A : E → E →L[ℂ] E) (P : Submodule ℂ E) : Prop :=
  ∀ᵐ y ∂complexVolume ↥(Pᗮ),
    sliceMass P (N ∩ D) (fun z => ENNReal.ofReal (planeTrace A P z)) y < ⊤ →
      ∀ g : P → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        tsupport g ⊆ sectionMap y.val P.subtypeₗᵢ ⁻¹' N →
          ∀ v w t : P, exteriorTest (complexVolume ↥P) (sectionMap y.val P.subtypeₗᵢ ⁻¹' D)
            (sectionForm y.val P.subtypeₗᵢ A) g v w t = 0

/-- Suppose that the coefficients are integrable on `N ∩ D`, that the trace of the form along `P`
has finite integral there, and that the restrictions to almost all translates of `P` are closed as
in `HasPlaneClosedness`. Then the exterior derivative of the extension by zero, tested against a
smooth function with compact support in `N`, vanishes on the triples (v, i v, w) with v, w ∈ `P`.
-/
theorem HasPlaneClosedness.test (h : HasPlaneClosedness D N A P)
    (hD : IsOpen D) (hN : IsOpen N) (hA : ContinuousOn A D)
    (hi : ∀ v w : E, IntegrableOn (fun z => realTwoForm (A z) v w) (N ∩ D) (complexVolume E))
    (hm : (∫⁻ z in N ∩ D, ENNReal.ofReal (planeTrace A P z) ∂complexVolume E) < ⊤)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ht : tsupport f ⊆ N)
    {v w : E} (hv : v ∈ P) (hw : w ∈ P) :
    exteriorTest (complexVolume E) D A f v (Complex.I • v) w = 0 := by
  have hmeas : AEMeasurable (fun z => ENNReal.ofReal (planeTrace A P z))
      ((complexVolume E).restrict (N ∩ D)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((planeTrace_continuousOn hA P).mono inter_subset_right).aestronglyMeasurable
        (hN.inter hD).measurableSet).aemeasurable
  have hmass := sliceMass_ae_lt_top P (hN.inter hD).measurableSet hmeas hm
  let vP : P := ⟨v, hv⟩
  let wP : P := ⟨w, hw⟩
  have hs : ∀ᵐ y ∂complexVolume ↥(Pᗮ),
      ∀ g : P → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ sectionMap y.val P.subtypeₗᵢ ⁻¹' N →
      exteriorTest (complexVolume ↥P) (sectionMap y.val P.subtypeₗᵢ ⁻¹' D)
        (sectionForm y.val P.subtypeₗᵢ A) g vP (Complex.I • vP) wP = 0 := by
    filter_upwards [h, hmass] with y hy hyfin
    intro g hg hgc hgt
    exact hy hyfin g hg hgc hgt _ _ _
  exact exteriorTest_eq_zero_of_slices hD.measurableSet hi hf hc ht vP (Complex.I • vP) wP hs

end KahlerExtension
