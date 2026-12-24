module

public import KahlerExtension.Foundations.Pluripolar.SectionPole
public import KahlerExtension.Ambient.Extensions
public import KahlerExtension.Cutoffs.PolarDefect.Polar

/-!
# Polarity on almost every translate of a subspace

The missing part of the ambient region is pluripolar by Lemma 3.3. Slicing
gives pluripolarity on almost every translate of each complex subspace, which
is what the plane argument of Section 5 uses. For a prescribed two-plane
section see `IsClosedZeroExtension.polar_section`.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E} {A : E → E →L[ℂ] E}

/-- Lemma 3.3 for the ambient region, restricted to almost every translate of a
subspace. No hypothesis on plane capacities is needed. -/
theorem ambient_polar_ae
    (hD : IsOpen D) (hA : ContDiffOn ℝ ∞ A D) (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v)
    (hcut : HasSmoothCutoffs D A) (P : Submodule ℂ E) :
    ∀ᵐ y ∂complexVolume ↥(Pᗮ), IsPluripolar
      (sectionMap y.val P.subtypeₗᵢ ⁻¹' (ambientRegion (complexVolume E) D A \ D)) :=
  ((isClosedZeroExtension_ambientRegion (complexVolume E) D A).isPluripolar_sdiff hD
    ((ambientRegion_subset (complexVolume E) D A).trans interior_subset) hA hp hcut).section P

end KahlerExtension
