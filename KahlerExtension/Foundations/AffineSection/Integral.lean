module

public import KahlerExtension.Foundations.AffineSection.Signed

/-!
# Integrable functions in orthogonal coordinates

Use real-valued integration on the entire plane for the compact
directional tests in Lemma 6.3.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Fubini's theorem** for a complex subspace `P`. For an integrable real function f on `E`, the
integrals of f over the translates `y + P` form an integrable function of `y` in the orthogonal
complement of `P`, and its integral is the integral of f over `E`. -/
theorem integral_family (P : Submodule ℂ E) {f : E → ℝ}
    (h : Integrable f (complexVolume E)) :
    let J := fun y : (Pᗮ : Submodule ℂ E) =>
      ∫ z : P, f (sectionMap y.val P.subtypeₗᵢ z) ∂complexVolume ↥P
    Integrable J (complexVolume ↥(Pᗮ)) ∧
      (∫ y, J y ∂complexVolume ↥(Pᗮ)) = ∫ x, f x ∂complexVolume E := by
  let T : (Pᗮ : Submodule ℂ E) × P → E := fun z => (z.1 : E) + (z.2 : E)
  have hT : MeasurePreserving T ((complexVolume ↥(Pᗮ)).prod (complexVolume ↥P))
      (complexVolume E) := orthogonal_sum_preserving P
  have hprod : Integrable (f ∘ T) ((complexVolume ↥(Pᗮ)).prod (complexVolume ↥P)) :=
    hT.integrable_comp_of_integrable h
  dsimp only
  constructor
  · simpa only [T, Function.comp_def, sectionMap, Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype] using
      hprod.integral_prod_left
  · calc
      _ = ∫ z : (Pᗮ : Submodule ℂ E) × P, f (T z) ∂((complexVolume ↥(Pᗮ)).prod (complexVolume ↥P)) := by
        simpa only [T, Function.comp_def, sectionMap, Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype] using (integral_prod _ hprod).symm
      _ = ∫ x, f x ∂complexVolume E := by
        have hm := h.aestronglyMeasurable
        rw [← hT.map_eq] at hm ⊢
        exact (integral_map hT.measurable.aemeasurable hm).symm

/-- For a compact set `F` the volumes of its sections by the translates `y + P` form an integrable
function of `y` in the orthogonal complement of `P`, and its integral is the volume of `F`. -/
theorem volume_family (P : Submodule ℂ E) {F : Set E} (hF : IsCompact F) :
    let J := fun y : (Pᗮ : Submodule ℂ E) =>
      (complexVolume ↥P).real (sectionMap y.val P.subtypeₗᵢ ⁻¹' F)
    Integrable J (complexVolume ↥(Pᗮ)) ∧
      (∫ y, J y ∂complexVolume ↥(Pᗮ)) = (complexVolume E).real F := by
  have hI : Integrable (F.indicator (fun _ => (1 : ℝ))) (complexVolume E) :=
    (integrable_indicator_iff hF.measurableSet).2 (integrableOn_const hF.measure_ne_top)
  have hfam := integral_family P hI
  dsimp only at hfam ⊢
  have he (y : (Pᗮ : Submodule ℂ E)) :
      (∫ z : P, F.indicator (fun _ => (1 : ℝ)) (sectionMap y.val P.subtypeₗᵢ z)
        ∂complexVolume ↥P) =
        (complexVolume ↥P).real (sectionMap y.val P.subtypeₗᵢ ⁻¹' F) := by
    have hs : MeasurableSet (sectionMap y.val P.subtypeₗᵢ ⁻¹' F) :=
      hF.measurableSet.preimage (sectionMap_isometry y.val P.subtypeₗᵢ).continuous.measurable
    have hfun : (fun z : P => F.indicator (fun _ => (1 : ℝ))
        (sectionMap y.val P.subtypeₗᵢ z)) =
        (sectionMap y.val P.subtypeₗᵢ ⁻¹' F).indicator (fun _ => (1 : ℝ)) := by
      funext z
      by_cases hz : sectionMap y.val P.subtypeₗᵢ z ∈ F <;> simp [hz]
    rw [hfun, integral_indicator hs]
    simp [integral_const, measureReal_def]
  refine ⟨?_, ?_⟩
  · simpa only [he] using hfam.1
  · calc
      _ = ∫ x, F.indicator (fun _ => (1 : ℝ)) x ∂complexVolume E := by
        simpa only [he] using hfam.2
      _ = (complexVolume E).real F := by
        rw [integral_indicator hF.measurableSet]
        simp [integral_const, measureReal_def]

end KahlerExtension
