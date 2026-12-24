module

public import KahlerExtension.Foundations.AffineSection.Nonnegative

/-!
# Finite mass on translated sections

Formula (6.8) for a possibly infinite mass. The mass inequality
on almost all planes gives a finite integral on the whole region,
hence finite mass on almost all planes. The same principle applies to
both metric and energy estimates in Lemmas 6.2 and 6.3.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Topology
open scoped InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

/-- The intrinsic integral over the translate y + P in the given Borel set. -/
def sliceMass (P : Submodule ℂ E) (B : Set E) (f : E → ℝ≥0∞) (y : Pᗮ) : ℝ≥0∞ :=
  ∫⁻ x : P in {x | (y : E) + (x : E) ∈ B}, f ((y : E) + (x : E)) ∂complexVolume ↥P

variable {P : Submodule ℂ E} {B K : Set E} {f g : E → ℝ≥0∞}

private theorem sliceMass_aemeasurable (P : Submodule ℂ E) (hB : MeasurableSet B)
    (hf : AEMeasurable f ((complexVolume E).restrict B)) :
    AEMeasurable (sliceMass P B f) (complexVolume ↥(Pᗮ)) := by
  let g : (Pᗮ : Submodule ℂ E) × P → E := fun z => (z.1 : E) + (z.2 : E)
  have hg : MeasurePreserving g ((complexVolume ↥(Pᗮ)).prod (complexVolume ↥P))
      (complexVolume E) := orthogonal_sum_preserving P
  have hi : AEMeasurable (B.indicator f) (complexVolume E) :=
    (aemeasurable_indicator_iff hB).2 hf
  have hic : AEMeasurable (fun z => B.indicator f (g z))
      ((complexVolume ↥(Pᗮ)).prod (complexVolume ↥P)) :=
    (hg.map_eq ▸ hi).comp_aemeasurable hg.aemeasurable
  have heq : (fun y : (Pᗮ : Submodule ℂ E) =>
      ∫⁻ x : P, B.indicator f ((y : E) + (x : E)) ∂complexVolume ↥P) =
      sliceMass P B f := by
    funext y
    have hs : MeasurableSet {x : P | (y : E) + (x : E) ∈ B} :=
      hB.preimage (measurable_const.add measurable_subtypeVal)
    unfold sliceMass
    rw [← lintegral_indicator hs]
    apply lintegral_congr
    intro x
    rfl
  exact heq ▸ hic.lintegral_prod_right'

/-- If a nonnegative function has finite integral over a measurable set `B`, then its integral over
the section of `B` by `y + P` is finite for almost every `y` in the orthogonal complement of `P`. -/
theorem sliceMass_ae_lt_top (P : Submodule ℂ E) (hB : MeasurableSet B)
    (hf : AEMeasurable f ((complexVolume E).restrict B))
    (hfin : (∫⁻ z in B, f z ∂complexVolume E) < ∞) :
    ∀ᵐ y ∂complexVolume ↥(Pᗮ), sliceMass P B f y < ∞ := by
  apply ae_lt_top' (sliceMass_aemeasurable P hB hf)
  change (∫⁻ y : (Pᗮ : Submodule ℂ E), ∫⁻ x : P in
      {x | (y : E) + (x : E) ∈ B}, f ((y : E) + (x : E))
      ∂complexVolume ↥P ∂complexVolume ↥(Pᗮ)) ≠ ∞
  rw [← lintegral_slices P hB hf]
  exact hfin.ne

/-- Suppose that g has finite integral over `K` and that, for one finite constant `C` and almost
every translate `y + P`, the integral of f over the section of `B` is at most `C` times the integral
of g over the section of `K`. Then f has finite integral over `B`. -/
theorem lintegral_lt_top_of_slice_bound (hB : MeasurableSet B) (hK : MeasurableSet K)
    (hf : AEMeasurable f ((complexVolume E).restrict B))
    (hg : AEMeasurable g ((complexVolume E).restrict K))
    (hfin : (∫⁻ z in K, g z ∂complexVolume E) < ∞)
    {C : ℝ≥0∞} (hC : C < ∞)
    (hle : ∀ᵐ y ∂complexVolume ↥(Pᗮ), sliceMass P B f y ≤ C * sliceMass P K g y) :
    (∫⁻ z in B, f z ∂complexVolume E) < ∞ := by
  rw [lintegral_slices P hB hf]
  change (∫⁻ y, sliceMass P B f y ∂complexVolume ↥(Pᗮ)) < ∞
  calc
    _ ≤ ∫⁻ y, C * sliceMass P K g y ∂complexVolume ↥(Pᗮ) :=
      lintegral_mono_ae hle
    _ = C * ∫⁻ y, sliceMass P K g y ∂complexVolume ↥(Pᗮ) :=
      lintegral_const_mul' C _ hC.ne
    _ = C * ∫⁻ z in K, g z ∂complexVolume E := by
      rw [lintegral_slices P hK hg]
      rfl
    _ < ∞ := ENNReal.mul_lt_top hC hfin

end KahlerExtension
