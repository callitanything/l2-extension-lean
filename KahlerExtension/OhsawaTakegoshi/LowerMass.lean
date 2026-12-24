module

public import KahlerExtension.OhsawaTakegoshi.PowerMass
public import KahlerExtension.OhsawaTakegoshi.StepSquare

/-!
# Upper estimate for the next extension

Integrated square inequality in (2) of Chen, arXiv:2612.27301,
for the regular hyperplane input in Lemma 2.3.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ENNReal ComplexConjugate

namespace KahlerExtension

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {D : Set E} {w F p : E → ℂ} {k : ℕ} {ρ : E → ℝ}

/-- If the disc factor is nonnegative on D, the power mass of F - w p at exponent k is at most
the mass of F at exponent k + 1 plus the mass of w̄ F - p at exponent k. Here w, F and the weight
are continuous on D, and p is arbitrary. -/
theorem lower_powerMass (hD : MeasurableSet D)
    (hw : ContinuousOn w D) (hρ : ContinuousOn ρ D)
    (hF : ContinuousOn F D)
    (ha : ∀ z ∈ D, 0 ≤ discFactor w z) :
    powerMass μ D w ρ k (fun z => F z - w z * p z) ≤
      powerMass μ D w ρ (k+1) F +
      powerMass μ D w ρ k (fun z => conj (w z) * F z - p z) := by
  let X : E → ℝ := fun z => ‖F z‖ ^ 2 * Real.exp (-ρ z) * discFactor w z ^ (k + 1)
  let Y : E → ℝ := fun z => ‖conj (w z) * F z - p z‖ ^ 2 * Real.exp (-ρ z) * discFactor w z ^ k
  have hXc : ContinuousOn X D := by
    dsimp [X, discFactor]
    fun_prop
  have hXm : AEMeasurable (fun z => ENNReal.ofReal (X z)) (μ.restrict D) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hXc.aestronglyMeasurable hD).aemeasurable
  unfold powerMass
  calc
    _ ≤ ∫⁻ z in D, (ENNReal.ofReal (X z) + ENNReal.ofReal (Y z)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hD] with z hz
      have hfactor : 0 ≤ Real.exp (-ρ z) * discFactor w z ^ k :=
        mul_nonneg (Real.exp_pos _).le (pow_nonneg (ha z hz) _)
      have hh := mul_le_mul_of_nonneg_right (lower_square (w z) (F z) (p z) (ha z hz)) hfactor
      have hX : 0 ≤ X z := by
        dsimp [X]; exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (pow_nonneg (ha z hz) _)
      have hY : 0 ≤ Y z := by
        dsimp [Y]; exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (pow_nonneg (ha z hz) _)
      rw [← ENNReal.ofReal_add hX hY]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = ‖F z - w z * p z‖ ^ 2 * (Real.exp (-ρ z) * discFactor w z ^ k) := by ring
        _ ≤ (discFactor w z * ‖F z‖ ^ 2 + ‖conj (w z) * F z - p z‖ ^ 2) *
            (Real.exp (-ρ z) * discFactor w z ^ k) := hh
        _ = X z + Y z := by dsimp [X, Y]; rw [pow_succ]; ring
    _ = _ := lintegral_add_left' hXm _

end KahlerExtension
