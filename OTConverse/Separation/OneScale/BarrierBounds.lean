module

public import OTConverse.Separation.OneScale.Barriers

/-! # Bounds for the polynomial barriers -/

@[expose] public section

noncomputable section

open Set Metric Finset
open scoped BigOperators Classical

namespace OTConverse

/-- The small scale used by the polynomial barriers. -/
def barrierAlpha (n : ℕ) : ℝ := 1 / (16 * (n + 1 : ℝ))

/-- The coefficient of the common polynomial perturbation. -/
def barrierCoeff (n : ℕ) : ℂ := (barrierAlpha n / (4 * (n + 1 : ℝ)) : ℝ)

/-- The barrier scale is positive and small. -/
theorem barrierAlpha_bounds (n : ℕ) : 0 < barrierAlpha n ∧
    3 * barrierAlpha n * n < 1 / 4 ∧ 3 * barrierAlpha n ≤ 1 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : 0 < 16 * ((n : ℝ) + 1) := by positivity
  unfold barrierAlpha
  constructor
  · positivity
  constructor
  · have he : 3 * (1 / (16 * ((n : ℝ) + 1))) * n =
        (3 * n) / (16 * ((n : ℝ) + 1)) := by ring
    rw [he, div_lt_iff₀ hd]
    nlinarith
  · have he : 3 * (1 / (16 * ((n : ℝ) + 1))) =
        3 / (16 * ((n : ℝ) + 1)) := by ring
    rw [he, div_le_iff₀ hd]
    nlinarith

/-- The perturbation coefficient is nonzero. -/
theorem barrierCoeff_ne_zero (n : ℕ) : barrierCoeff n ≠ 0 := by
  have ha := (barrierAlpha_bounds n).1
  have hb : 0 < barrierAlpha n / (4 * (n + 1 : ℝ)) := by positivity
  change ((barrierAlpha n / (4 * (n + 1 : ℝ)) : ℝ) : ℂ) ≠ 0
  exact_mod_cast hb.ne'

/-- On the unit ball the common perturbation has norm at most one quarter of the
barrier scale. -/
theorem barrierPerturbation_bound {n : ℕ} (z : EuclideanSpace ℂ (Fin n))
    (hz : ‖z‖ ≤ 1) : ‖barrierPerturbation (barrierCoeff n) z‖ ≤ barrierAlpha n / 4 := by
  have hcoord (j : Fin n) : ‖z j‖ ≤ 1 := (PiLp.norm_apply_le z j).trans hz
  have hsum : ‖∑ j : Fin n, (z j) ^ (j.val + 2)‖ ≤ n := by
    calc
      _ ≤ ∑ j : Fin n, ‖(z j) ^ (j.val + 2)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hcoord j)
      _ = n := by simp
  have ha : 0 ≤ barrierAlpha n := (barrierAlpha_bounds n).1.le
  have hc : 0 ≤ barrierAlpha n / (4 * (n + 1 : ℝ)) := by positivity
  have hratio : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    linarith
  calc
    ‖barrierPerturbation (barrierCoeff n) z‖ =
        (barrierAlpha n / (4 * (n + 1 : ℝ))) *
          ‖∑ j : Fin n, (z j) ^ (j.val + 2)‖ := by
            rw [barrierPerturbation, norm_mul]
            congr 1
            change ‖((barrierAlpha n / (4 * (n + 1 : ℝ)) : ℝ) : ℂ)‖ = _
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    _ ≤ (barrierAlpha n / (4 * (n + 1 : ℝ))) * n :=
      mul_le_mul_of_nonneg_left hsum hc
    _ ≤ barrierAlpha n / 4 := by
      have : (barrierAlpha n / (4 * (n + 1 : ℝ))) * n =
          barrierAlpha n / 4 * ((n : ℝ) / (n + 1)) := by
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      rw [this]
      exact mul_le_of_le_one_right (div_nonneg ha (by norm_num)) hratio

end OTConverse
