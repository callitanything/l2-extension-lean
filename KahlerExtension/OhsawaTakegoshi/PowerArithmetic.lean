module

public import KahlerExtension.OhsawaTakegoshi.PowerMass
public import Mathlib.Tactic.LinearCombination

/-!
# Arithmetic in the weight-lowering step

Keep the factor k + 1 on the mass at level k throughout the
iteration. No division by the section integral is involved.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace KahlerExtension

/-- Arithmetic in [0, ∞] for the weight-lowering step. If Y and B are finite, X ≤ Y + B and
(k + 2) B ≤ X, then (k + 1) X ≤ (k + 2) Y. -/
theorem lower_power_arithmetic (k : ℕ) {X Y B : ℝ≥0∞} (hY : Y < ⊤) (hB : B < ⊤)
    (hX : X ≤ Y + B) (hBX : ((k : ℝ≥0∞) + 2) * B ≤ X) :
    ((k : ℝ≥0∞) + 1) * X ≤ ((k : ℝ≥0∞) + 2) * Y := by
  have hXfin : X < ⊤ := lt_of_le_of_lt hX (ENNReal.add_lt_top.mpr ⟨hY, hB⟩)
  have ha := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hY.ne, hB.ne⟩) hX
  have hb := ENNReal.toReal_mono hXfin.ne hBX
  rw [ENNReal.toReal_add hY.ne hB.ne] at ha
  have hc1 : ((k : ℝ≥0∞) + 1).toReal = (k : ℝ) + 1 := by
    rw [ENNReal.toReal_add (by simp) (by simp)]
    simp
  have hc2 : ((k : ℝ≥0∞) + 2).toReal = (k : ℝ) + 2 := by
    rw [ENNReal.toReal_add (by simp) (by simp)]
    simp
  rw [ENNReal.toReal_mul, hc2] at hb
  have hlfin : ((k : ℝ≥0∞) + 1) * X ≠ ⊤ := (ENNReal.mul_lt_top (by finiteness) hXfin).ne
  have hrfin : ((k : ℝ≥0∞) + 2) * Y ≠ ⊤ := (ENNReal.mul_lt_top (by finiteness) hY).ne
  apply (ENNReal.toReal_le_toReal hlfin hrfin).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, hc1, hc2]
  nlinarith

/-- Let Q k be [0, ∞]-valued functions such that every x satisfying P with Q (k+1) x finite
admits y satisfying P with (k + 1) Q k y ≤ (k + 2) Q (k+1) x. Then every x satisfying P with Q m
x finite admits y satisfying P with Q 0 y ≤ (m + 1) Q m x. -/
theorem lower_power_iterate {α : Type*} {P : α → Prop} (Q : ℕ → α → ℝ≥0∞)
    (step : ∀ (k : ℕ) (x : α), P x → Q (k+1) x < ⊤ →
      ∃ y : α, P y ∧ ((k : ℝ≥0∞) + 1) * Q k y ≤ ((k : ℝ≥0∞) + 2) * Q (k+1) x)
    (m : ℕ) (x : α) (hx : P x) (hf : Q m x < ⊤) :
    ∃ y : α, P y ∧ Q 0 y ≤ ((m : ℝ≥0∞) + 1) * Q m x := by
  induction m generalizing x with
  | zero =>
      exact ⟨x, hx, by simp⟩
  | succ m ih =>
      obtain ⟨y, hy, hle⟩ := step m x hx hf
      have hfinprod : ((m : ℝ≥0∞) + 1) * Q m y < ⊤ :=
        lt_of_le_of_lt hle (ENNReal.mul_lt_top (by finiteness) hf)
      have hfin : Q m y < ⊤ := ENNReal.lt_top_of_mul_ne_top_right hfinprod.ne (by simp)
      obtain ⟨z, hz, hzle⟩ := ih y hy hfin
      refine ⟨z, hz, ?_⟩
      have hcoeff : ((m + 1 : ℕ) : ℝ≥0∞) + 1 = (m : ℝ≥0∞) + 2 := by push_cast; norm_num [add_assoc]
      rw [hcoeff]
      exact hzle.trans hle

end KahlerExtension
