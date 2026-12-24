module

public import KahlerExtension.Foundations.AffineSection.OrthProduct
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Slicing an integrable density

Apply (6.8) to the signed integrands in the test for closedness
of the zero extension, including the one-point complement.
-/

public section

noncomputable section

open Set MeasureTheory Topology
open scoped InnerProductSpace

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

/-- **Fubini's theorem** for a complex subspace `P`, formula (6.8) for integrable real functions.
The integral over a measurable set `B` is the integral, over `y` in the orthogonal complement of
`P`, of the integrals over the sections of `B` by `y + P`. -/
theorem integral_slices (P : Submodule ℂ E) {B : Set E} (hB : MeasurableSet B)
    {f : E → ℝ} (hf : IntegrableOn f B (complexVolume E)) :
    (∫ z in B, f z ∂complexVolume E) =
      ∫ y : (Pᗮ : Submodule ℂ E), ∫ x : P in {x | (y : E) + (x : E) ∈ B},
        f ((y : E) + (x : E)) ∂complexVolume ↥P ∂complexVolume ↥(Pᗮ) := by
  let T : (Pᗮ : Submodule ℂ E) × P → E := fun z => (z.1 : E) + (z.2 : E)
  have hT : MeasurePreserving T ((complexVolume ↥(Pᗮ)).prod (complexVolume ↥P))
      (complexVolume E) := orthogonal_sum_preserving P
  have hg : Integrable (B.indicator f) (complexVolume E) :=
    (integrable_indicator_iff hB).2 hf
  have hprod : Integrable ((B.indicator f) ∘ T)
      ((complexVolume ↥(Pᗮ)).prod (complexVolume ↥P)) := hT.integrable_comp_of_integrable hg
  calc
    _ = ∫ z, B.indicator f z ∂complexVolume E := (integral_indicator hB).symm
    _ = ∫ z, B.indicator f (T z) ∂((complexVolume ↥(Pᗮ)).prod (complexVolume ↥P)) := by
      have hm := hg.aestronglyMeasurable
      rw [← hT.map_eq] at hm ⊢
      exact integral_map hT.measurable.aemeasurable hm
    _ = ∫ y : (Pᗮ : Submodule ℂ E), ∫ x : P, B.indicator f ((y : E) + (x : E))
        ∂complexVolume ↥P ∂complexVolume ↥(Pᗮ) := integral_prod _ hprod
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      have hm : MeasurableSet {x : P | (y : E) + (x : E) ∈ B} :=
        hB.preimage ((continuous_const.add continuous_subtypeVal).measurable)
      rw [← integral_indicator hm]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : (y : E) + (x : E) ∈ B <;> simp [hx]

end KahlerExtension
