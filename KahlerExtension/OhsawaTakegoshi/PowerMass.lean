module

public import KahlerExtension.Foundations.WeightedIntegral
public import KahlerExtension.Foundations.Plurisubharmonic.TruncateWeight

/-!
# Weighted masses in the normal coordinate

For the proof of Lemma 2.3 by Chen's weight-lowering argument,
the factor in the normal direction is 1 − |w|². Its positivity
on a set is required in the lemmas using this definition.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}
  {D : Set E} {w F : E → ℂ} {u : E → ℝ} {k : ℕ}

/-- Distance factor in the normal unit disc. -/
def discFactor (w : E → ℂ) (z : E) : ℝ := 1 - ‖w z‖ ^ 2

/-- Squared mass with an additional integral power of the disc factor. -/
def powerMass (μ : Measure E) (D : Set E) (w : E → ℂ) (u : E → ℝ)
    (k : ℕ) (F : E → ℂ) : ℝ≥0∞ :=
  ∫⁻ z in D, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-u z) * discFactor w z ^ k) ∂μ

/-- The power mass at exponent zero is the weighted integral of F with weight u. -/
theorem powerMass_zero :
    powerMass μ D w u 0 F = weightedIntegral μ D F (fun z => (u z : EReal)) := by
  simp [powerMass, weightedIntegral, weightedDensity_coe]

/-- If the disc factor is nonnegative on D, the power mass at any exponent is at most the one at
exponent zero. -/
theorem powerMass_le (hD : MeasurableSet D) (hw : ∀ z ∈ D, 0 ≤ discFactor w z) :
    powerMass μ D w u k F ≤ powerMass μ D w u 0 F := by
  unfold powerMass
  apply setLIntegral_mono' hD
  intro z hz
  apply ENNReal.ofReal_le_ofReal
  have hlo : 0 ≤ discFactor w z := hw z hz
  have hhi : discFactor w z ≤ 1 := by dsimp [discFactor]; nlinarith [sq_nonneg ‖w z‖]
  have hp : discFactor w z ^ k ≤ 1 := pow_le_one₀ hlo hhi
  have hbase : 0 ≤ ‖F z‖ ^ 2 * Real.exp (-u z) := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  simpa using mul_le_mul_of_nonneg_left hp hbase

end KahlerExtension
