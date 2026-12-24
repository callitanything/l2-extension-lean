module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Singular weights and continuation without loss of mass

For Lemma 7.1 of the manuscript, use nonnegative extended integrals throughout.
A pole of the weight contributes zero at a zero of the function and infinity
elsewhere. No integrability or measurability of an arbitrary extension off
its domain is built into the definition.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KahlerExtension

/-- The density in (1.1), including the convention at a pole. -/
def weightedDensity (z : ℂ) (t : EReal) : ℝ≥0∞ :=
  ENNReal.ofReal (‖z‖ ^ 2) * EReal.exp (-t)

/-- The weighted density is zero where the function vanishes, also at a pole of the weight. -/
@[simp] theorem weightedDensity_zero (t : EReal) : weightedDensity 0 t = 0 := by
  simp [weightedDensity]

/-- At a pole of the weight, where φ = -∞, the weighted density of a nonzero value is infinite. -/
theorem weightedDensity_bot {z : ℂ} (hz : z ≠ 0) : weightedDensity z ⊥ = ∞ := by
  rw [weightedDensity, EReal.neg_bot, EReal.exp_top, ENNReal.mul_top]
  simp [hz]

/-- At a finite value `t` of the weight the weighted density is |z|² e^{-t}. -/
theorem weightedDensity_coe (z : ℂ) (t : ℝ) :
    weightedDensity z t = ENNReal.ofReal (‖z‖ ^ 2 * Real.exp (-t)) := by
  rw [weightedDensity, ← EReal.coe_neg, EReal.exp_coe, ← ENNReal.ofReal_mul (sq_nonneg ‖z‖)]

variable {E : Type*} [MeasurableSpace E]

/-- The weighted square integral, not its square root. -/
def weightedIntegral (μ : Measure E) (U : Set E) (f : E → ℂ) (φ : E → EReal) : ℝ≥0∞ :=
  ∫⁻ z in U, weightedDensity (f z) (φ z) ∂μ

variable {μ : Measure E} {X Y : Set E} {f F : E → ℂ} {φ ψ : E → EReal}

/-- The weighted integral is monotone in the domain of integration. -/
theorem weightedIntegral_mono_set (h : X ⊆ Y) :
    weightedIntegral μ X f φ ≤ weightedIntegral μ Y f φ := by
  exact lintegral_mono_set h

/-- A local upper bound on the weight controls the unweighted square integral. -/
theorem unweighted_le_of_le (hX : MeasurableSet X) {c : ℝ} (hφ : ∀ z ∈ X, φ z ≤ c) :
    (∫⁻ z in X, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ) ≤
      EReal.exp c * weightedIntegral μ X f φ := by
  have hc0 : EReal.exp c ≠ 0 := by simp [Real.exp_pos]
  have hcfin : EReal.exp c ≠ ∞ := by simp
  rw [weightedIntegral, ← lintegral_const_mul' _ _ hcfin]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hX] with z hz
  have he : EReal.exp (-(c : EReal)) ≤ EReal.exp (-φ z) :=
    EReal.exp_monotone (EReal.neg_le_neg_iff.mpr (hφ z hz))
  have hone : 1 ≤ EReal.exp c * EReal.exp (-φ z) := by
    calc
      1 = EReal.exp c * EReal.exp (-(c : EReal)) := by
        rw [EReal.exp_neg, ENNReal.mul_inv_cancel hc0 hcfin]
      _ ≤ EReal.exp c * EReal.exp (-φ z) := by gcongr
  calc
    ENNReal.ofReal (‖f z‖ ^ 2) = ENNReal.ofReal (‖f z‖ ^ 2) * 1 := by simp
    _ ≤ ENNReal.ofReal (‖f z‖ ^ 2) * (EReal.exp c * EReal.exp (-φ z)) :=
      by gcongr
    _ = EReal.exp c * weightedDensity (f z) (φ z) := by
      simp only [weightedDensity]; ac_rfl

/-- The measure-theoretic step of (7.1). Only the defect in the part reached
by the original data must be null. The rest of the larger set may have mass. -/
theorem weightedIntegral_eq_of_zero_off {Y₀ : Set E}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (hXY : X ⊆ Y)
    (hnull : μ (Y₀ \ X) = 0) (hf : EqOn F f X) (hφ : EqOn ψ φ X)
    (hzero : EqOn F 0 (Y \ Y₀)) :
    weightedIntegral μ Y F ψ = weightedIntegral μ X f φ := by
  have hnullae : ∀ᵐ z ∂μ, z ∉ Y₀ \ X := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hnull
  have hzero_int : (∫⁻ z in Y \ X, weightedDensity (F z) (ψ z) ∂μ) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem (hY.diff hX), ae_restrict_of_ae hnullae] with z hz hn
    have hz0 : z ∈ Y \ Y₀ := ⟨hz.1, fun hy => hn ⟨hy, hz.2⟩⟩
    simp [hzero hz0]
  have hmatch : (∫⁻ z in X, weightedDensity (F z) (ψ z) ∂μ) =
      ∫⁻ z in X, weightedDensity (f z) (φ z) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hX] with z hz
    rw [hf hz, hφ hz]
  unfold weightedIntegral
  have hsplit := lintegral_inter_add_sdiff (μ := μ) (fun z => weightedDensity (F z) (ψ z)) Y hX
  rw [inter_eq_right.mpr hXY, hzero_int, add_zero] at hsplit
  exact hsplit.symm.trans hmatch

end KahlerExtension
