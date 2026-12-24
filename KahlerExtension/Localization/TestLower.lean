module

public import KahlerExtension.Localization.MAContinuity

/-!
# A lower bound on the comparison region

On an open neighborhood of a compact in Proposition 4.1 the
comparison weight has a positive lower bound.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {S : Set E} {w f : E → ℝ} {c : ℝ} {μ : Measure E}
  [μ.IsAddHaarMeasure] {V : Set E}

/-- Let w be a bounded smooth plurisubharmonic test on the compact set S and f ≥ 0 a C² function
with compact support in S. If f ≥ c on the measurable set V ⊆ S, then c times the integral over V
of the Monge–Ampère density of w is at most the integral of f times that density. -/
theorem weighted_mass_lower (hw : IsUnitLeviTest S w) (hS : IsCompact S)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (hfS : tsupport f ⊆ S)
    (hf0 : ∀ z, 0 ≤ f z) (hV : MeasurableSet V) (hVS : V ⊆ S)
    (hcf : ∀ z ∈ V, c ≤ f z) (a b : E) :
    c * (∫ z in V, planeMongeAmpere w a b z ∂μ) ≤
      ∫ z, f z * planeMongeAmpere w a b z ∂μ := by
  let m : E → ℝ := planeMongeAmpere w a b
  have hi : Integrable (fun z => f z * m z) μ := (ma_by_parts (μ := μ) hw.1 hf hfc a b).2.1
  have hm : IntegrableOn m V μ := unit_integrableOn (μ := μ) hw hS hVS a b
  have hind : Integrable (V.indicator (fun z => c * m z)) μ :=
    (integrable_indicator_iff hV).2 (hm.const_mul c)
  have hpoint (z : E) : V.indicator (fun z => c * m z) z ≤ f z * m z := by
    by_cases hz : z ∈ V
    · rw [indicator_of_mem hz]
      exact mul_le_mul_of_nonneg_right (hcf z hz) (hw.planeMongeAmpere_nonneg a b (hVS hz))
    · rw [indicator_of_notMem hz]
      by_cases hzS : z ∈ S
      · exact mul_nonneg (hf0 z) (hw.planeMongeAmpere_nonneg a b hzS)
      · have hz' : z ∉ tsupport f := fun hh => hzS (hfS hh)
        simp [image_eq_zero_of_notMem_tsupport hz']
  have hh := integral_mono hind hi hpoint
  rw [integral_indicator hV, integral_const_mul] at hh
  exact hh

end KahlerExtension
