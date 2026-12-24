module

public import KahlerExtension.Foundations.MongeAmpere.SmoothCapacity

/-!
# Passing a smooth mixed bound to the open part

In the planar argument for Lemma 3.3 convergence is only used on
the original part of the compact core.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [MeasurableSpace E] {F : Set E} {f : E → ℝ} {c : ℝ} {μ : Measure E}

/-- Let vₙ ≥ 0 be integrable on E with integrals at most c. If vₙ converges to f at
every point of the measurable set F, then f is integrable on F with integral at most c. No
convergence outside F is assumed. -/
theorem integral_fatou_core (hF : MeasurableSet F)
    {v : ℕ → E → ℝ} (hi : ∀ n, Integrable (v n) μ)
    (hp : ∀ n z, 0 ≤ v n z) (hb : ∀ n, (∫ z, v n z ∂μ) ≤ c)
    (hl : ∀ z ∈ F, Tendsto (fun n => v n z) atTop (𝓝 (f z))) :
    IntegrableOn f F μ ∧ (∫ z in F, f z ∂μ) ≤ c := by
  have hC : 0 ≤ c := (integral_nonneg (hp 0)).trans (hb 0)
  have hlim : ∀ᵐ z ∂μ.restrict F, Tendsto (fun n => v n z) atTop (𝓝 (f z)) := by
    filter_upwards [ae_restrict_mem hF] with z hz
    exact hl z hz
  have hfmeas : AEStronglyMeasurable f (μ.restrict F) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable.restrict) hlim
  have hf0 : ∀ᵐ z ∂μ.restrict F, 0 ≤ f z := by
    filter_upwards [hlim] with z hz
    have hh : ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ v n z := Filter.Eventually.of_forall (fun n => hp n z)
    exact ge_of_tendsto hz hh
  have hm (n : ℕ) : AEMeasurable (fun z => ENNReal.ofReal (v n z)) (μ.restrict F) :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((hi n).aemeasurable.restrict)
  have hbound : (∫⁻ z in F, ENNReal.ofReal (f z) ∂μ) ≤ ENNReal.ofReal c := by
    calc
      _ ≤ ∫⁻ z in F, Filter.liminf (fun n => ENNReal.ofReal (v n z)) atTop ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hlim] with z hz
        rw [(ENNReal.tendsto_ofReal hz).liminf_eq]
      _ ≤ Filter.liminf (fun n => ∫⁻ z in F, ENNReal.ofReal (v n z) ∂μ) atTop :=
        lintegral_liminf_le' hm
      _ ≤ ENNReal.ofReal c := by
        apply Filter.liminf_le_of_frequently_le'
        apply Filter.Frequently.of_forall
        intro n
        calc
          _ ≤ ∫⁻ z, ENNReal.ofReal (v n z) ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
          _ = ENNReal.ofReal (∫ z, v n z ∂μ) :=
            (ofReal_integral_eq_lintegral_ofReal (hi n) (Filter.Eventually.of_forall (hp n))).symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal (hb n)
  have hfi : IntegrableOn f F μ := ⟨hfmeas,
    (hasFiniteIntegral_iff_ofReal hf0).2 (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top)⟩
  refine ⟨hfi, ?_⟩
  have he := ofReal_integral_eq_lintegral_ofReal hfi hf0
  have h' : ENNReal.ofReal (∫ z in F, f z ∂μ) ≤ ENNReal.ofReal c := by rw [he]; exact hbound
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp h'

end KahlerExtension
