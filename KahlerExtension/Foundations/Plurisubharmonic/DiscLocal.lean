module

public import KahlerExtension.Foundations.Plurisubharmonic.Radial
public import KahlerExtension.Foundations.Plurisubharmonic.MinPrinciple

/-!
# Global supermean from local circular inequalities

For the locality step in Lemma 5.2, the compact rotation group
makes the local inequalities uniform at each interior radius.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

/-- Let `w ≥ 0` be a lower semicontinuous extended-real function on `ℂ`. Suppose that near each
point `z` of the open unit disc the mean of `w` over every sufficiently small circle with center
sufficiently close to `z` is at most the value at the center. Then the mean of `w` over the unit
circle is at most `w 0`. -/
theorem disc_supermean {w : ℂ → ℝ≥0∞} (hw : LowerSemicontinuous w)
    (h : ∀ z : ℂ, ‖z‖ < 1 → ∀ᶠ p : ℂ × ℂ in 𝓝 (z, 0),
      (∫⁻ a : Circle, w (p.1 + (a : ℂ) * p.2) ∂circleLaw) ≤ w p.1) :
    (∫⁻ a : Circle, w (a : ℂ) ∂circleLaw) ≤ w 0 := by
  have hlocal : ∀ z : ℂ, ‖z‖ < 1 → LocalSupermean (radialMean w) z := by
    intro z hz
    have huniform : ∀ᶠ v : ℂ in 𝓝 0, ∀ a : Circle,
        (∫⁻ b : Circle, w ((a : ℂ) * z + (b : ℂ) * ((a : ℂ) * v)) ∂circleLaw) ≤ w ((a : ℂ) * z) := by
      have hh : ∀ a ∈ (univ : Set Circle), ∀ᶠ p : ℂ × Circle in 𝓝 (0, a),
          (∫⁻ b : Circle, w ((p.2 : ℂ) * z + (b : ℂ) * ((p.2 : ℂ) * p.1)) ∂circleLaw) ≤
            w ((p.2 : ℂ) * z) := by
        intro a ha
        have haz : ‖(a : ℂ) * z‖ < 1 := by simpa [norm_mul] using hz
        have he := h ((a : ℂ) * z) haz
        have hc : Continuous (fun p : ℂ × Circle => ((p.2 : ℂ) * z, (p.2 : ℂ) * p.1)) := by fun_prop
        have hct : Tendsto (fun p : ℂ × Circle => ((p.2 : ℂ) * z, (p.2 : ℂ) * p.1))
            (𝓝 (0, a)) (𝓝 ((a : ℂ) * z, 0)) := by
          simpa using hc.continuousAt.tendsto (x := (0, a))
        exact hct.eventually he
      have ht := (isCompact_univ : IsCompact (univ : Set Circle)).eventually_forall_of_forall_eventually
        (x₀ := (0 : ℂ)) (P := fun v a => (∫⁻ b : Circle,
          w ((a : ℂ) * z + (b : ℂ) * ((a : ℂ) * v)) ∂circleLaw) ≤ w ((a : ℂ) * z)) hh
      filter_upwards [ht] with v hv a
      exact hv a (mem_univ a)
    filter_upwards [huniform] with v hv
    exact lintegral_radialMean_le hw.measurable hv
  have hbound : ∀ z : ℂ, ‖z‖ = 1 →
      (∫⁻ a : Circle, w (a : ℂ) ∂circleLaw) ≤ radialMean w z := by
    intro z hz
    rw [radialMean_unit w hz]
  have hh := disc_minimum (lowerSemicontinuous_radialMean hw) hlocal hbound
  simpa [radialMean_zero] using hh

end KahlerExtension
