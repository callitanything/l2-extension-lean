module

public import KahlerExtension.Extension.SectionTrace.MassDerivative
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Integral over all translations

Integrating over translations in the full ambient space avoids
any exceptional restrictions of the original metric in Lemma 7.1.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {S : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] [MeasurableSpace S]
  [BorelSpace S] {ν : Measure S} [ν.IsAddHaarMeasure] {u : E → ℝ} {θ : S → ℝ}

/-- If θ and u are continuous and integrable, then the translated mass of u is integrable over the
ambient space, and its integral is the product of the integrals of θ and u. -/
theorem translatedMass_integral (L : S →ₗᵢ[ℂ] E) (hc : Continuous θ) (hθ : Integrable θ ν)
    (huc : Continuous u) (hu : Integrable u μ) :
    Integrable (translatedMass ν L θ u) μ ∧
      (∫ y, translatedMass ν L θ u y ∂μ) = (∫ z, θ z ∂ν) * ∫ y, u y ∂μ := by
  let F : S × E → ℝ := fun q => θ q.1 * u (q.2 + L q.1)
  have hF : Continuous F := by
    dsimp [F]
    exact (hc.comp continuous_fst).mul (huc.comp (continuous_snd.add (L.continuous.comp continuous_fst)))
  have hsec (z : S) : Integrable (fun y => F (z, y)) μ := by
    have hh := (measurePreserving_add_right μ (L z)).integrable_comp_of_integrable hu
    exact hh.const_mul (θ z)
  have hnorm (z : S) : (∫ y, ‖F (z, y)‖ ∂μ) =
      ‖θ z‖ * ∫ y, ‖u y‖ ∂μ := by
    simp only [F, norm_mul, integral_const_mul]
    rw [integral_add_right_eq_self (fun y => ‖u y‖) (L z)]
  have hprod : Integrable F (ν.prod μ) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).2
    constructor
    · exact Eventually.of_forall hsec
    · simp_rw [hnorm]
      exact hθ.norm.mul_const _
  refine ⟨?_, ?_⟩
  · exact hprod.integral_prod_right
  · change (∫ y, ∫ z, F (z, y) ∂ν ∂μ) = _
    rw [← integral_integral_swap hprod]
    simp only [F, integral_const_mul, integral_add_right_eq_self]
    rw [integral_mul_const]

end KahlerExtension
