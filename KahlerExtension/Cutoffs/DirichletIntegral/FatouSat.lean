module

public import KahlerExtension.Cutoffs.DirichletIntegral.Saturation

/-!
# From bounded contractions to integrability

A bound uniform in the saturation index gives a local integral
bound by Fatou's lemma. Monotonicity in the index is not needed.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [MeasurableSpace E] {u : E → ℝ} {μ : Measure E} {C : ℝ}

/-- A nonnegative measurable function whose saturations are all integrable with integrals at most
C is integrable. -/
theorem integrable_of_sat_bound (hum : Measurable u) (hu0 : ∀ z, 0 ≤ u z)
    (hi : ∀ n : ℕ, Integrable (saturation n ∘ u) μ)
    (hb : ∀ n : ℕ, (∫ z, saturation n (u z) ∂μ) ≤ C) :
    Integrable u μ := by
  have hm (n : ℕ) : AEMeasurable (fun z => ENNReal.ofReal (saturation n (u z))) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hi n).aemeasurable
  have hbound : (∫⁻ z, ENNReal.ofReal (u z) ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ z, Filter.liminf (fun n : ℕ => ENNReal.ofReal (saturation n (u z))) atTop ∂μ := by
        apply lintegral_congr
        intro z
        exact ((ENNReal.tendsto_ofReal (saturation_tendsto (u z))).liminf_eq).symm
      _ ≤ Filter.liminf (fun n : ℕ => ∫⁻ z, ENNReal.ofReal (saturation n (u z)) ∂μ) atTop :=
        lintegral_liminf_le' hm
      _ ≤ ENNReal.ofReal C := by
        apply Filter.liminf_le_of_frequently_le'
        apply Filter.Eventually.frequently
        filter_upwards with n
        calc
          _ = ENNReal.ofReal (∫ z, saturation n (u z) ∂μ) :=
            (ofReal_integral_eq_lintegral_ofReal (hi n)
              (Filter.Eventually.of_forall (fun z => (saturation_bounds n (hu0 z)).1))).symm
          _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hb n)
  exact ⟨hum.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hu0)).2
      (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top)⟩

end KahlerExtension
