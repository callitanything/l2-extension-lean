module

public import KahlerExtension.Foundations.AffineSection.Volume
public import KahlerExtension.Foundations.WeightedIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Scaling the weighted norm

Dilation by the reciprocal radius reduces the diameter in Lemma 2.3.
We state the change of variables with the larger norm on the left,
including the rank-zero case.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {r : ℝ}

/-- Change of variables under the dilation z ↦ r z with r > 0. The weighted integral over D
equals r to the real dimension of E times the weighted integral of the dilated function and
weight over r⁻¹ D. The set, the function and the weight are arbitrary. -/
theorem weightedIntegral_dilate (hr : 0 < r)
    (D : Set E) (f : E → ℂ) (φ : E → EReal) :
    weightedIntegral μ D f φ =
      ENNReal.ofReal r ^ (finrank ℝ E) *
        weightedIntegral μ ((fun z : E => r • z) ⁻¹' D)
          (fun z => f (r • z)) (fun z => φ (r • z)) := by
  let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero (ne_of_gt hr)))).toMeasurableEquiv
  let Q : E → ℝ≥0∞ := fun z => weightedDensity (f (r • z)) (φ (r • z))
  have hmap : Measure.map e μ = (ENNReal.ofReal r ^ finrank ℝ E) • μ := by
    have hh := Measure.map_addHaar_smul μ (r := r⁻¹) (inv_ne_zero (ne_of_gt hr))
    have he : (fun z : E => r⁻¹ • z) = e := rfl
    rw [he] at hh
    have hfac : ENNReal.ofReal |((r⁻¹) ^ finrank ℝ E)⁻¹| = ENNReal.ofReal r ^ finrank ℝ E := by
      rw [inv_pow, inv_inv, abs_of_pos (pow_pos hr _), ENNReal.ofReal_pow hr.le]
    rw [hfac] at hh
    exact hh
  have hpre : e ⁻¹' ((fun z : E => r • z) ⁻¹' D) = D := by
    ext z
    change r • (r⁻¹ • z) ∈ D ↔ z ∈ D
    simp [smul_smul, ne_of_gt hr]
  have hrest := e.restrict_map μ ((fun z : E => r • z) ⁻¹' D)
  rw [hmap, hpre] at hrest
  have hint := e.measurableEmbedding.lintegral_map (μ := μ.restrict D) Q
  rw [← hrest, Measure.restrict_smul, lintegral_smul_measure] at hint
  unfold weightedIntegral
  have heq : (fun z => Q (e z)) = (fun z => weightedDensity (f z) (φ z)) := by
    funext z
    change weightedDensity (f (r • (r⁻¹ • z))) (φ (r • (r⁻¹ • z))) = _
    simp [smul_smul, ne_of_gt hr]
  rw [heq] at hint
  exact hint.symm

end KahlerExtension
