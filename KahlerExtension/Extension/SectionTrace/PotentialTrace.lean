module

public import KahlerExtension.Extension.FromMetric
public import KahlerExtension.Foundations.Plurisubharmonic.Directional
public import KahlerExtension.Extension.SectionTrace.TraceSum

/-!
# Local trace mass from potentials

On a section, only the reached points of Lemma 7.1 require mass bounds.
The potential supplied by Theorem 1.2(b) is used on the smaller domain
and can have poles at the other points.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [ν.IsAddHaarMeasure]
  {m : ℕ}

/-- If a continuous field on the open set `D` has local plurisubharmonic potentials on `G`, then
it has finite trace mass near each point of `G` in the closure of `D`. The potentials are C² at
the points of `D` and may take the value -∞ elsewhere. -/
theorem HasLocalLeviPotentials.trace {D G : Set S} {A : S → S →L[ℂ] S}
    (h : HasLocalLeviPotentials D G (formValue ∘ A))
    (hD : IsOpen D) (hA : ContinuousOn A D) (b : OrthonormalBasis (Fin m) ℂ S) :
    HasLocalTraceMass ν D G b A := by
  intro x hx
  obtain ⟨U, hU, hxU, hp⟩ := h x hx.1
  obtain ⟨B, hB, hxB, hBU, hm⟩ := hp.finite_directional_mass (μ := ν) hU hD ⟨hxU, hx.2⟩
  refine ⟨B, hB, hxB, ?_⟩
  apply traceDensity_lintegral_lt_top b (hB.inter hD).measurableSet _ hm
  intro v
  have ha : ContinuousOn (fun z => A z v) (B ∩ D) :=
    (hA.mono inter_subset_right).clm_apply continuousOn_const
  have hi : ContinuousOn (fun z => inner ℂ v (A z v)) (B ∩ D) := continuousOn_const.inner ha
  exact hi.re

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {D G : Set E} {A : E → E →L[ℂ] E}

/-- If a continuous field on the open set `D` has local plurisubharmonic potentials on `G`, then
its restriction to every affine section has finite trace mass near each point of the section of
`G` in the closure of the section of `D`. -/
theorem HasLocalLeviPotentials.section_trace (h : HasLocalLeviPotentials D G (formValue ∘ A))
    (hD : IsOpen D) (hA : ContinuousOn A D) (a : E)
    (L : S →ₗᵢ[ℂ] E) (b : OrthonormalBasis (Fin m) ℂ S) :
    HasLocalTraceMass ν (sectionMap a L ⁻¹' D) (sectionMap a L ⁻¹' G) b (sectionForm a L A) := by
  have hp := h.affine a L.toContinuousLinearMap
  have heq : (fun z v => (formValue ∘ A) (a + L.toContinuousLinearMap z) (L.toContinuousLinearMap v)) =
      (formValue ∘ sectionForm a L A) := by
    funext z v
    simp only [Function.comp_apply, sectionForm_apply, sectionMap]
    rfl
  rw [heq] at hp
  apply hp.trace (hD.preimage (sectionMap_isometry a L).continuous) (sectionForm_continuousOn hA a L) b

end KahlerExtension
