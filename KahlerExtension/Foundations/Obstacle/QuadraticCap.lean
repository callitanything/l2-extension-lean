module

public import KahlerExtension.Foundations.Obstacle.ObstacleBase

/-!
# Quadratic bounds for an inner obstacle and an outer ball

For Lemma 2.2 the two constraints have a positive margin
in the radius. A common penalty controls the remaining points.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] {r t R H τ : ℝ}

/-- Let `0 < t < R < r < H`, `τ > 0` and `τ (H² - R²) ≤ 1`. There is a single `C > 0` such that
`τ (‖z - p‖² - R²)` is at most `C ‖z - y‖²` for all `z` and all `y ∈ ball p t`, and at most
`1 + C ‖z - y‖²` for all `z` and all `y ∈ closedBall p r`. -/
theorem exists_quadratic_cap (ht : 0 < t) (htR : t < R) (hR : R < r) (hr : r < H)
    (hτ : 0 < τ) (hτH : τ * (H ^ 2 - R ^ 2) ≤ 1) (p : E) :
    ∃ C : ℝ, 0 < C ∧
      (∀ z y : E, y ∈ ball p t → τ * (‖z - p‖ ^ 2 - R ^ 2) ≤ C * ‖z - y‖ ^ 2) ∧
      (∀ z y : E, y ∈ closedBall p r →
        τ * (‖z - p‖ ^ 2 - R ^ 2) ≤ 1 + C * ‖z - y‖ ^ 2) := by
  let δ : ℝ := min (R - t) (H - r)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ R - t := min_le_left _ _
  have hδ2 : δ ≤ H - r := min_le_right _ _
  have hR0 : 0 < R := ht.trans htR
  have hr0 : 0 < r := hR0.trans hR
  let A : ℝ := 1 + r / δ
  have hA : 0 < A := by dsimp [A]; positivity
  let C : ℝ := τ * A ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have htri (z y : E) : ‖z - p‖ ≤ ‖z - y‖ + ‖y - p‖ := by
    have hh := norm_add_le (z - y) (y - p)
    have he : z - y + (y - p) = z - p := by abel
    rwa [he] at hh
  have hfar (z y : E) (hy : ‖y - p‖ ≤ r) (hd : δ ≤ ‖z - y‖) :
      τ * (‖z - p‖ ^ 2 - R ^ 2) ≤ C * ‖z - y‖ ^ 2 := by
    have hratio : r ≤ (r / δ) * ‖z - y‖ := by
      have hh := mul_le_mul_of_nonneg_left hd (div_nonneg hr0.le hδ.le)
      have he : (r / δ) * δ = r := by field_simp
      linarith
    have hn : ‖z - p‖ ≤ A * ‖z - y‖ := by
      dsimp [A]
      nlinarith [htri z y]
    have hs : ‖z - p‖ ^ 2 ≤ (A * ‖z - y‖) ^ 2 := by
      nlinarith [norm_nonneg (z - p), norm_nonneg (z - y)]
    dsimp [C]
    nlinarith [sq_nonneg R, mul_nonneg hτ.le (sub_nonneg.mpr hs)]
  refine ⟨C, hC, ?_, ?_⟩
  · intro z y hy
    have hy' : ‖y - p‖ < t := by simpa [mem_ball, dist_eq_norm] using hy
    by_cases hd : δ ≤ ‖z - y‖
    · exact hfar z y (by linarith) hd
    · have hnear : ‖z - p‖ ≤ R := by have hh := htri z y; linarith
      have hh : ‖z - p‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (z - p)]
      have hc0 : 0 ≤ C * ‖z - y‖ ^ 2 := mul_nonneg hC.le (sq_nonneg _)
      nlinarith
  · intro z y hy
    have hy' : ‖y - p‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hy
    by_cases hd : δ ≤ ‖z - y‖
    · have hh := hfar z y hy' hd
      linarith
    · have hnear : ‖z - p‖ ≤ H := by have hh := htri z y; linarith
      have hH0 : 0 ≤ H := by linarith
      have hh : ‖z - p‖ ^ 2 ≤ H ^ 2 := by nlinarith [norm_nonneg (z - p)]
      have hc0 : 0 ≤ C * ‖z - y‖ ^ 2 := mul_nonneg hC.le (sq_nonneg _)
      nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr hh)]

end KahlerExtension
