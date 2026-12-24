module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith

/-!
# A compactly supported quadratic test for trace mass

An auxiliary argument for the local mass step of Lemma 7.1. The positive
part of a concave quadratic is positive on a smaller ball and has a
one-sided bound on its second differences even across its zero set.
-/

@[expose] public section

noncomputable section

open Set Metric

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E]

/-- The positive part of `R² - ‖z - x‖²`. -/
def ballTest (x : E) (R : ℝ) (z : E) : ℝ := max 0 (R ^ 2 - ‖z - x‖ ^ 2)

/-- The function `ballTest x R` is continuous. -/
theorem ballTest_continuous (x : E) (R : ℝ) : Continuous (ballTest x R) := by
  unfold ballTest
  fun_prop

/-- The values of `ballTest x R` lie in `[0, R²]`. -/
theorem ballTest_mem (x : E) (R : ℝ) (z : E) :
    ballTest x R z ∈ Icc (0 : ℝ) (R ^ 2) := by
  unfold ballTest
  constructor
  · exact le_max_left _ _
  · exact max_le (sq_nonneg R) (by nlinarith [sq_nonneg ‖z - x‖])

/-- For `R > 0`, the function `ballTest x R` vanishes outside `ball x R`. -/
theorem ballTest_zero {x z : E} {R : ℝ} (hR : 0 < R) (hz : z ∉ ball x R) :
    ballTest x R z = 0 := by
  have hdist : R ≤ ‖z - x‖ := by
    have h : ¬ dist z x < R := by simpa [mem_ball] using hz
    simpa [dist_eq_norm] using not_lt.mp h
  have hn := norm_nonneg (z - x)
  unfold ballTest
  rw [max_eq_left]
  nlinarith

/-- For `R > 0`, the function `ballTest x R` is at least `R² / 2` on `ball x (R / 2)`. -/
theorem ballTest_lower {x z : E} {R : ℝ} (hR : 0 < R) (hz : z ∈ ball x (R / 2)) :
    R ^ 2 / 2 ≤ ballTest x R z := by
  have hdist : ‖z - x‖ < R / 2 := by simpa [mem_ball, dist_eq_norm] using hz
  have hn := norm_nonneg (z - x)
  have hbound : R ^ 2 / 2 ≤ R ^ 2 - ‖z - x‖ ^ 2 := by nlinarith [sq_nonneg (R / 2 - ‖z - x‖)]
  exact hbound.trans (le_max_right _ _)

variable [InnerProductSpace ℂ E]

/-- The centered second difference of `ballTest x R` at any point with displacement `v` is at
least `-2 ‖v‖²`. -/
theorem ballTest_second (x : E) (R : ℝ) (z v : E) :
    2 * ballTest x R z - 2 * ‖v‖ ^ 2 ≤ ballTest x R (z + v) + ballTest x R (z - v) := by
  have hpara := parallelogram_law_with_norm ℂ (z - x) v
  have hplus : (z + v) - x = (z - x) + v := by abel
  have hminus : (z - v) - x = (z - x) - v := by abel
  have hzero : 0 ≤ ballTest x R (z + v) + ballTest x R (z - v) :=
    add_nonneg (le_max_left _ _) (le_max_left _ _)
  by_cases h : R ^ 2 - ‖z - x‖ ^ 2 ≤ 0
  · rw [ballTest, max_eq_left h]
    nlinarith [sq_nonneg ‖v‖]
  · have hp := le_max_right (0 : ℝ) (R ^ 2 - ‖(z + v) - x‖ ^ 2)
    have hm := le_max_right (0 : ℝ) (R ^ 2 - ‖(z - v) - x‖ ^ 2)
    rw [ballTest, max_eq_right (le_of_not_ge h)]
    change R ^ 2 - ‖(z + v) - x‖ ^ 2 ≤ ballTest x R (z + v) at hp
    change R ^ 2 - ‖(z - v) - x‖ ^ 2 ≤ ballTest x R (z - v) at hm
    rw [hplus] at hp
    rw [hminus] at hm
    nlinarith

end KahlerExtension
