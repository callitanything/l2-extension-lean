module

public import KahlerExtension.OhsawaTakegoshi.PowerMass
public import KahlerExtension.OhsawaTakegoshi.StepSquare

/-!
# Using a minimum at the higher power

In the second estimate in Chen's weight-lowering argument a
competitor for the smaller exponent can be rescaled by the
constant lower bound on the disc factor.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {D : Set E} {w u q : E → ℂ} {k : ℕ} {ρ : E → ℝ} {t : ℝ}

/-- Assume that the disc factor is at least t > 0 on D and that u has finite power mass at
exponent k + 1, no larger than that of u - t q. Then at exponent k the mass of u is at most that
of u - (1 - |w|²) q. The functions w, u and the weight ρ are continuous on D, and q is arbitrary. -/
theorem shift_powerMass (hD : MeasurableSet D)
    (hw : ContinuousOn w D) (hρ : ContinuousOn ρ D) (hu : ContinuousOn u D)
    (ht : 0 < t) (ha : ∀ z ∈ D, t ≤ discFactor w z)
    (hfin : powerMass μ D w ρ (k+1) u < ⊤)
    (hmin : powerMass μ D w ρ (k+1) u ≤
      powerMass μ D w ρ (k+1) (fun z => u z - (t : ℂ) * q z)) :
    powerMass μ D w ρ k u ≤
      powerMass μ D w ρ k (fun z => u z - (discFactor w z : ℂ) * q z) := by
  let a : E → ℝ := discFactor w
  let B : E → ℝ := fun z => Real.exp (-ρ z) * a z ^ k
  let U : E → ℝ≥0∞ := fun z => ENNReal.ofReal (‖u z‖ ^ 2 * B z)
  let H : E → ℝ≥0∞ := fun z => ENNReal.ofReal (‖u z‖ ^ 2 * B z * a z)
  let P : E → ℝ≥0∞ := fun z => ENNReal.ofReal (‖u z - (t : ℂ) * q z‖ ^ 2 * B z * a z)
  let Q : E → ℝ≥0∞ := fun z => ENNReal.ofReal (‖u z - (a z : ℂ) * q z‖ ^ 2 * B z)
  have hUc : ContinuousOn (fun z => ‖u z‖ ^ 2 * B z) D := by
    dsimp [B, a, discFactor]
    fun_prop
  have hHc : ContinuousOn (fun z => ‖u z‖ ^ 2 * B z * a z) D := by
    dsimp [B, a, discFactor]
    fun_prop
  have hUm : AEMeasurable U (μ.restrict D) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hUc.aestronglyMeasurable hD).aemeasurable
  have hHm : AEMeasurable H (μ.restrict D) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hHc.aestronglyMeasurable hD).aemeasurable
  have hpoint : ∀ᵐ z ∂μ.restrict D, ENNReal.ofReal t * U z + P z ≤
      ENNReal.ofReal t * Q z + H z := by
    filter_upwards [ae_restrict_mem hD] with z hz
    have ha0 : 0 ≤ a z := le_trans ht.le (ha z hz)
    have hB : 0 ≤ B z := mul_nonneg (Real.exp_pos _).le (pow_nonneg ha0 _)
    have hU : 0 ≤ ‖u z‖ ^ 2 * B z := mul_nonneg (sq_nonneg _) hB
    have hQ : 0 ≤ ‖u z - (a z : ℂ) * q z‖ ^ 2 * B z := mul_nonneg (sq_nonneg _) hB
    have hP : 0 ≤ ‖u z - (t : ℂ) * q z‖ ^ 2 * B z * a z := mul_nonneg (mul_nonneg (sq_nonneg _) hB) ha0
    have hH : 0 ≤ ‖u z‖ ^ 2 * B z * a z := mul_nonneg hU ha0
    dsimp [U, H, P, Q]
    rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul ht.le,
      ← ENNReal.ofReal_add (mul_nonneg ht.le hU) hP,
      ← ENNReal.ofReal_add (mul_nonneg ht.le hQ) hH]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_right (scaled_correction (u z) (q z) ht (ha z hz)) hB
    nlinarith
  have hInt := lintegral_mono_ae hpoint
  rw [lintegral_add_left' (hUm.const_mul _) _, lintegral_add_right' _ hHm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hInt
  have hU : (∫⁻ z in D, U z ∂μ) = powerMass μ D w ρ k u := by
    unfold powerMass; congr 1; funext z; dsimp [U, B, a]; congr 1; ring
  have hH : (∫⁻ z in D, H z ∂μ) = powerMass μ D w ρ (k + 1) u := by
    unfold powerMass; congr 1; funext z; dsimp [H, B, a]; rw [pow_succ]; congr 1; ring
  have hP : (∫⁻ z in D, P z ∂μ) = powerMass μ D w ρ (k + 1) (fun z => u z - (t : ℂ) * q z) := by
    unfold powerMass; congr 1; funext z; dsimp [P, B, a]; rw [pow_succ]; congr 1; ring
  have hQ : (∫⁻ z in D, Q z ∂μ) = powerMass μ D w ρ k (fun z => u z - (discFactor w z : ℂ) * q z) := by
    unfold powerMass; congr 1; funext z; dsimp [Q, B, a]; congr 1; ring
  rw [hU, hH, hP, hQ] at hInt
  have hcancel : ENNReal.ofReal t * powerMass μ D w ρ k u ≤
      ENNReal.ofReal t * powerMass μ D w ρ k (fun z => u z - (discFactor w z : ℂ) * q z) := by
    apply (ENNReal.add_le_add_iff_right hfin.ne).mp
    have hh : ENNReal.ofReal t * powerMass μ D w ρ k u + powerMass μ D w ρ (k + 1) u ≤
        ENNReal.ofReal t * powerMass μ D w ρ k u + powerMass μ D w ρ (k + 1) (fun z => u z - (t : ℂ) * q z) := by
      gcongr
    exact hh.trans hInt
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top).mp hcancel

end KahlerExtension
