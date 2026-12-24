module

public import KahlerExtension.Foundations.Plurisubharmonic.GluedBump

/-!
# Space for a quadratic competitor

For the smooth tests in Lemma 2.2 choose the inner
sphere before choosing a compact subset of the obstacle.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {r t : ℝ}

/-- Given `0 < t < r`, there are radii `t < R < s < r < H` and a coefficient `τ > 0` such that the
function `τ (ρ² - R²)` of the radius `ρ` is at most `1` at `ρ = H` and at least `1/2` at
`ρ = s`. -/
theorem exists_barrier_scale (ht : 0 < t) (htr : t < r) :
    ∃ s R H τ : ℝ, t < R ∧ R < s ∧ s < r ∧ r < H ∧
      0 < τ ∧ τ * (H ^ 2 - R ^ 2) ≤ 1 ∧ 1 / 2 ≤ τ * (s ^ 2 - R ^ 2) := by
  let R : ℝ := (2 * t + r) / 3
  let s : ℝ := (R + 9 * r) / 10
  let H : ℝ := r + (r - R) / 20
  have hR : t < R := by dsimp [R]; linarith
  have hRr : R < r := by dsimp [R]; linarith
  have hRs : R < s := by dsimp [s]; linarith
  have hsr : s < r := by dsimp [s]; linarith
  have hrH : r < H := by dsimp [H]; linarith
  have hR0 : 0 < R := ht.trans hR
  have hden : 0 < H ^ 2 - R ^ 2 := by nlinarith
  have hratio : H ^ 2 - R ^ 2 ≤ 2 * (s ^ 2 - R ^ 2) := by
    have hgap : 0 < r - R := by linarith
    have hm := mul_nonneg (le_of_lt hgap) (show 0 ≤ R by linarith)
    have hsq := sq_nonneg (r - R)
    dsimp [s, H]
    nlinarith
  refine ⟨s, R, H, (H ^ 2 - R ^ 2)⁻¹, hR, hRs, hsr, hrH, inv_pos.mpr hden, ?_, ?_⟩
  · rw [inv_mul_cancel₀ (ne_of_gt hden)]
  · have hm := mul_le_mul_of_nonneg_left hratio (inv_nonneg.mpr hden.le)
    have he : (H ^ 2 - R ^ 2)⁻¹ * (H ^ 2 - R ^ 2) = 1 := inv_mul_cancel₀ (ne_of_gt hden)
    nlinarith

end KahlerExtension
