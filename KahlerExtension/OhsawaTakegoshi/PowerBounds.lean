module

public import KahlerExtension.OhsawaTakegoshi.PowerMass

/-!
# Uniform comparison of consecutive norms

A fixed positive lower bound for the disc factor permits comparison
without assuming finite integrals in both weights.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}
  {D : Set E} {w F : E → ℂ} {u : E → ℝ} {k : ℕ} {t : ℝ}

/-- If the disc factor is at least t > 0 on D, then t times the power mass at exponent k is at
most the power mass at exponent k + 1. Neither mass is assumed finite. -/
theorem powerMass_compare (hD : MeasurableSet D)
    (ht : 0 < t) (hw : ∀ z ∈ D, t ≤ discFactor w z) :
    ENNReal.ofReal t * powerMass μ D w u k F ≤ powerMass μ D w u (k+1) F := by
  unfold powerMass
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' hD
  intro z hz
  rw [← ENNReal.ofReal_mul ht.le]
  apply ENNReal.ofReal_le_ofReal
  have hbase : 0 ≤ ‖F z‖ ^ 2 * Real.exp (-u z) * discFactor w z ^ k :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (pow_nonneg (le_trans ht.le (hw z hz)) _)
  have hh := mul_le_mul_of_nonneg_right (hw z hz) hbase
  simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hh

/-- If the disc factor is at least t > 0 on D, finiteness of the power mass at exponent k + 1
implies finiteness at exponent k. -/
theorem powerMass_finite_down (hD : MeasurableSet D)
    (ht : 0 < t) (hw : ∀ z ∈ D, t ≤ discFactor w z)
    (h : powerMass μ D w u (k+1) F < ⊤) : powerMass μ D w u k F < ⊤ := by
  apply ENNReal.lt_top_of_mul_ne_top_right ?_ (ne_of_gt (ENNReal.ofReal_pos.mpr ht))
  exact ne_of_lt (lt_of_le_of_lt (powerMass_compare hD ht hw) h)

/-- If the disc factor is positive on D, the power mass at exponent k + 2 of F divided by the
disc factor equals the power mass of F at exponent k. -/
theorem powerMass_div_factor (hD : MeasurableSet D)
    (hw : ∀ z ∈ D, 0 < discFactor w z) :
    powerMass μ D w u (k+2) (fun z => F z / (discFactor w z : ℂ)) =
      powerMass μ D w u k F := by
  unfold powerMass
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hD] with z hz
  have hd : 0 < discFactor w z := hw z hz
  have hd0 : discFactor w z ≠ 0 := ne_of_gt hd
  congr 1
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, pow_add]
  field_simp

end KahlerExtension
