module

public import KahlerExtension.Contact.Metric.PlaneClosed
public import KahlerExtension.Contact.Metric.PlaneMass
public import KahlerExtension.Foundations.AffineSection.Restriction

/-!
# Smooth forms in the plane estimates

The metric applications of Lemma 6.1 use only smooth closed forms.
For these applications it suffices to take the trace itself in (a).
The closedness test in (b) is local to N. The test vanishes outside N,
so the integral may be taken over the original open set.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Topology
open scoped InnerProductSpace ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

/-- Intrinsic trace integral with the normalization of (2.2). -/
def formMass (B : Set E) (T : E → E →L[ℂ] E) : ENNReal :=
  ∫⁻ z in B, ENNReal.ofReal
    (traceDensity (stdOrthonormalBasis ℂ E) (formValue ∘ T) z) ∂complexVolume E

/-- The two plane estimates for smooth forms, a restriction of Lemma 6.1. -/
def HasSmoothPlaneEstimates (D N F : Set E) (C : ENNReal) : Prop :=
  ∀ T : E → E →L[ℂ] E, ContDiffOn ℝ ∞ T D → IsClassicallyClosed D T →
    (∀ z ∈ D, ∀ v, 0 ≤ formValue (T z) v) →
    formMass (N ∩ D) T ≤ C * formMass (F ∩ D) T ∧
    (formMass (N ∩ D) T < ⊤ → ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ N → ∀ v w t, exteriorTest (complexVolume E) D T g v w t = 0)

variable {D N F : Set E} {A : E → E →L[ℂ] E} {P : Submodule ℂ E}

/-- Let `A` be smooth, nonnegative and classically closed on the open set `D`. If the estimates
for smooth forms hold on almost every translate of `P` with one finite constant, then `A` has the
mass bound and the closedness on almost all translates of `P`. -/
theorem metric_plane_estimates (hD : IsOpen D) (hA : ContDiffOn ℝ ∞ A D)
    (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v) (hcl : IsClassicallyClosed D A)
    {C : ENNReal} (hC : C < ⊤)
    (h : ∀ᵐ y ∂complexVolume ↥(Pᗮ),
      HasSmoothPlaneEstimates (sectionMap y.val P.subtypeₗᵢ ⁻¹' D)
        (sectionMap y.val P.subtypeₗᵢ ⁻¹' N) (sectionMap y.val P.subtypeₗᵢ ⁻¹' F) C) :
    HasPlaneMassBound D N F A P ∧ HasPlaneClosedness D N A P := by
  have hs : ∀ᵐ y ∂complexVolume ↥(Pᗮ),
      formMass ((sectionMap y.val P.subtypeₗᵢ ⁻¹' N) ∩
        (sectionMap y.val P.subtypeₗᵢ ⁻¹' D)) (sectionForm y.val P.subtypeₗᵢ A) ≤
      C * formMass ((sectionMap y.val P.subtypeₗᵢ ⁻¹' F) ∩
        (sectionMap y.val P.subtypeₗᵢ ⁻¹' D)) (sectionForm y.val P.subtypeₗᵢ A) ∧
      (formMass ((sectionMap y.val P.subtypeₗᵢ ⁻¹' N) ∩
        (sectionMap y.val P.subtypeₗᵢ ⁻¹' D)) (sectionForm y.val P.subtypeₗᵢ A) < ⊤ →
        ∀ g : P → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
          tsupport g ⊆ sectionMap y.val P.subtypeₗᵢ ⁻¹' N → ∀ v w t,
          exteriorTest (complexVolume ↥P) (sectionMap y.val P.subtypeₗᵢ ⁻¹' D)
            (sectionForm y.val P.subtypeₗᵢ A) g v w t = 0) := by
    filter_upwards [h] with y hy
    apply hy (sectionForm y.val P.subtypeₗᵢ A)
      (sectionForm_contDiffOn hA y.val P.subtypeₗᵢ)
      (hcl.section hD (hA.of_le (by simp)) y.val P.subtypeₗᵢ)
    intro z hz v
    simpa [sectionForm_apply] using hp (sectionMap y.val P.subtypeₗᵢ z) hz (v : E)
  constructor
  · refine ⟨C, hC, ?_⟩
    filter_upwards [hs] with y hy
    simpa only [sliceMass_eq_trace, formMass, preimage_inter] using hy.1
  · filter_upwards [hs] with y hy
    intro hfin
    apply hy.2
    simpa only [sliceMass_eq_trace, formMass, preimage_inter] using hfin

end KahlerExtension
