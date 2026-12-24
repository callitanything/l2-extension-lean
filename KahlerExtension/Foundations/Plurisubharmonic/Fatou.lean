module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# An integral bound from a one-sided limit

Fatou's lemma on the smooth locus in Lemma 7.1. Positivity almost
everywhere is required only for small positive parameters. No limit
is prescribed outside the set of interest.
-/

public section

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- Let `u r` be integrable functions that, for all sufficiently small `r > 0`, are nonnegative
almost everywhere and have integral at most `C`. If at every point of a measurable set `S` the
values `u r z` converge, as `r` tends to zero from above, to a limit that is at least `q z`, then
the integral over `S` of the positive part of `q` is at most the positive part of `C`. -/
theorem lintegral_bound_of_local_limit {S : Set E} (hS : MeasurableSet S)
    {u : ℝ → E → ℝ} {q : E → ℝ} {C : ℝ}
    (hi : ∀ r, Integrable (u r) μ)
    (hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂μ, 0 ≤ u r z)
    (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫ z, u r z ∂μ) ≤ C)
    (hl : ∀ z ∈ S, ∃ l, q z ≤ l ∧ Tendsto (fun r => u r z) (𝓝[>] 0) (𝓝 l)) :
    (∫⁻ z in S, ENNReal.ofReal (q z) ∂μ) ≤ ENNReal.ofReal C := by
  let F : ℝ → E → ℝ≥0∞ := fun r z => ENNReal.ofReal (u r z)
  have hmeas (r : ℝ) : AEMeasurable (F r) (μ.restrict S) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hi r).aemeasurable |>.mono_ac Measure.restrict_le_self.absolutelyContinuous
  calc
    (∫⁻ z in S, ENNReal.ofReal (q z) ∂μ) ≤
        ∫⁻ z in S, Filter.liminf (fun r => F r z) (𝓝[>] (0 : ℝ)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with z hz
      obtain ⟨l, hle, hlim⟩ := hl z hz
      have heq : Filter.liminf (fun r => F r z) (𝓝[>] (0 : ℝ)) = ENNReal.ofReal l :=
        (ENNReal.tendsto_ofReal hlim).liminf_eq
      rw [heq]
      exact ENNReal.ofReal_le_ofReal hle
    _ ≤ Filter.liminf (fun r => ∫⁻ z in S, F r z ∂μ) (𝓝[>] (0 : ℝ)) :=
      lintegral_liminf_le' hmeas
    _ ≤ ENNReal.ofReal C := by
      apply Filter.liminf_le_of_frequently_le'
      apply Filter.Eventually.frequently
      filter_upwards [hp, hb] with r hrp hrb
      calc
        (∫⁻ z in S, F r z ∂μ) ≤ ∫⁻ z, F r z ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
        _ = ENNReal.ofReal (∫ z, u r z ∂μ) := (ofReal_integral_eq_lintegral_ofReal (hi r) hrp).symm
        _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hrb

end KahlerExtension
