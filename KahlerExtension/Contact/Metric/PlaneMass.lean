module

public import KahlerExtension.Foundations.AffineSection.Mass
public import KahlerExtension.Foundations.AffineSection.PlaneCoefficient

/-!
# Integrating the plane estimate for the metric

For Lemma 6.2, specialize Lemma 6.1(a) to the trace density of
the restricted metric. The finite comparison constant may depend
on the direction. It is independent of the translation.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Topology
open scoped InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {D N G F : Set E} {A : E → E →L[ℂ] E}
  {P : Submodule ℂ E}

/-- The part of (6.2) used for the metric. -/
def HasPlaneMassBound (D N F : Set E) (A : E → E →L[ℂ] E) (P : Submodule ℂ E) : Prop :=
  ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ᵐ y ∂complexVolume ↥(Pᗮ),
      sliceMass P (N ∩ D) (fun z => ENNReal.ofReal (planeTrace A P z)) y ≤
      C * sliceMass P (F ∩ D) (fun z => ENNReal.ofReal (planeTrace A P z)) y

/-- If the slice mass of the trace along `P` over `N` is bounded, on almost every translate, by a
fixed finite multiple of that over a compact set `F`, and the coefficients are locally integrable
on a set `G` that contains `F`, then the positive part of the trace along `P` has finite integral
over `N ∩ D`. For a Kähler form the trace is nonnegative. -/
theorem HasPlaneMassBound.finite (hm : HasPlaneMassBound D N F A P)
    (hD : IsOpen D) (hN : IsOpen N) (hA : ContinuousOn A D)
    (hF : IsCompact F) (hs : F ⊆ G)
    (hi : HasLocalCoefficients (complexVolume E) D G A) :
    (∫⁻ z in N ∩ D, ENNReal.ofReal (planeTrace A P z) ∂complexVolume E) < ∞ := by
  obtain ⟨C, hC, hle⟩ := hm
  have hND : MeasurableSet (N ∩ D) := hN.measurableSet.inter hD.measurableSet
  have hFD : MeasurableSet (F ∩ D) := hF.measurableSet.inter hD.measurableSet
  have htrace := planeTrace_continuousOn hA P
  have hf : AEMeasurable (fun z => ENNReal.ofReal (planeTrace A P z))
      ((complexVolume E).restrict (N ∩ D)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((htrace.mono inter_subset_right).aemeasurable hND)
  have hg : AEMeasurable (fun z => ENNReal.ofReal (planeTrace A P z))
      ((complexVolume E).restrict (F ∩ D)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((htrace.mono inter_subset_right).aemeasurable hFD)
  have hfin := (hi.compact_planeTrace hF hs P).lintegral_lt_top
  exact lintegral_lt_top_of_slice_bound hND hFD hf hg hfin hC hle

/-- The slice mass of the positive part of the trace of `A` along `P` over the translate y + `P`
equals the integral of the positive part of the trace density of the restricted form
`sectionForm`, taken over the part of the section in `B`. -/
theorem sliceMass_eq_trace (A : E → E →L[ℂ] E) (B : Set E) (P : Submodule ℂ E) (y : Pᗮ) :
    sliceMass P B (fun z => ENNReal.ofReal (planeTrace A P z)) y =
      ∫⁻ x in sectionMap y.val P.subtypeₗᵢ ⁻¹' B,
        ENNReal.ofReal (traceDensity (stdOrthonormalBasis ℂ P)
          (formValue ∘ sectionForm y.val P.subtypeₗᵢ A) x) ∂complexVolume ↥P := by
  unfold sliceMass
  apply lintegral_congr
  intro x
  change ENNReal.ofReal (planeTrace A P ((y : E) + (x : E))) = _
  rw [planeTrace_on_section]

end KahlerExtension
