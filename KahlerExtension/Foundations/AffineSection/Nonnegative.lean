module

public import KahlerExtension.Foundations.AffineSection.OrthProduct

/-!
# Slicing a nonnegative density

Formula (6.8) for nonnegative densities in coordinates adapted to
the plane. The function only needs to be measurable on the tested set.
-/

public section

noncomputable section

open Set MeasureTheory Topology
open scoped InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

/-- **Tonelli's theorem** for a complex subspace `P`, formula (6.8) for nonnegative densities. The
integral of a nonnegative function over a measurable set `B` is the integral, over `y` in the
orthogonal complement of `P`, of its integrals over the sections of `B` by `y + P`. -/
theorem lintegral_slices (P : Submodule ℂ E) {B : Set E} (hB : MeasurableSet B)
    {f : E → ℝ≥0∞} (hf : AEMeasurable f ((complexVolume E).restrict B)) :
    (∫⁻ z in B, f z ∂complexVolume E) =
      ∫⁻ y : (Pᗮ : Submodule ℂ E), ∫⁻ x : P in {x | (y : E) + (x : E) ∈ B},
        f ((y : E) + (x : E)) ∂complexVolume ↥P ∂complexVolume ↥(Pᗮ) := by
  let g : (Pᗮ : Submodule ℂ E) × P → E := fun z => (z.1 : E) + (z.2 : E)
  have hg : MeasurePreserving g ((complexVolume ↥(Pᗮ)).prod (complexVolume ↥P))
      (complexVolume E) := orthogonal_sum_preserving P
  have hi : AEMeasurable (B.indicator f) (complexVolume E) :=
    (aemeasurable_indicator_iff hB).2 hf
  have hic : AEMeasurable (fun z => B.indicator f (g z))
      ((complexVolume ↥(Pᗮ)).prod (complexVolume ↥P)) :=
    (hg.map_eq ▸ hi).comp_aemeasurable hg.aemeasurable
  calc
    (∫⁻ z in B, f z ∂complexVolume E) = ∫⁻ z, B.indicator f z ∂complexVolume E :=
      (lintegral_indicator hB f).symm
    _ = ∫⁻ z, B.indicator f (g z) ∂((complexVolume ↥(Pᗮ)).prod (complexVolume ↥P)) :=
      (hg.lintegral_comp' hi).symm
    _ = ∫⁻ y : (Pᗮ : Submodule ℂ E), ∫⁻ x : P,
        B.indicator f ((y : E) + (x : E)) ∂complexVolume ↥P ∂complexVolume ↥(Pᗮ) :=
      lintegral_prod _ hic
    _ = _ := by
      apply lintegral_congr
      intro y
      have hs : MeasurableSet {x : P | (y : E) + (x : E) ∈ B} :=
        hB.preimage (measurable_const.add measurable_subtypeVal)
      rw [← lintegral_indicator hs]
      apply lintegral_congr
      intro x
      rfl

end KahlerExtension
