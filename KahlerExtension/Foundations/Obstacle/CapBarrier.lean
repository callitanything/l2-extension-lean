module

public import KahlerExtension.Foundations.Obstacle.QuadraticCap
public import KahlerExtension.Foundations.Plurisubharmonic.GluedBump

/-!
# The radial competitor obeys the constraints

The boundary layer in the smooth tests for Lemma 2.2
has a radial lower barrier that is independent of the inner compact.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {F : Set E} {p : E}
  {r t R H τ : ℝ}

/-- Let `F ⊆ ball p t` with `0 < t < R < r < H`, `τ > 0` and `τ (H² - R²) ≤ 1`. For some `C > 0`
the function `τ (‖z - p‖² - R²)` is a minorant in the sense of `IsMinorant` for the constraints of
height `0` at the points of `F` and height `1` at the points of `closedBall p r`. -/
theorem radial_minorant (hF : F ⊆ ball p t)
    (ht : 0 < t) (htR : t < R) (hR : R < r) (hr : r < H)
    (hτ : 0 < τ) (hτH : τ * (H ^ 2 - R ^ 2) ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ IsMinorant
      {z : E × ℝ | (z.1 ∈ F ∧ z.2 = 0) ∨ (z.1 ∈ closedBall p r ∧ z.2 = 1)}
      C (fun z => τ * (‖z - p‖ ^ 2 - R ^ 2)) := by
  obtain ⟨C, hC, hfirst, hsecond⟩ := exists_quadratic_cap ht htR hR hr hτ hτH p
  refine ⟨C, hC, ?_⟩
  let f : E → ℝ := fun z => τ * (‖z - p‖ ^ 2 - R ^ 2)
  have hnorm : ContDiff ℝ 2 (fun z : E => ‖z - p‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℂ
  have hbase : ContDiff ℝ 2 (fun z : E => ‖z - p‖ ^ 2 - R ^ 2) := hnorm.sub contDiff_const
  have hf : ContDiff ℝ 2 f := contDiff_const.mul hbase
  refine ⟨hf.continuous, isPSHOn_of_levi hf ?_, ?_⟩
  · intro z hz v
    have hh := leviValue_add (p := z) hnorm.contDiffAt
      ((contDiff_const.neg : ContDiff ℝ 2 (fun _ : E => -(R ^ 2))).contDiffAt) v
    have hz0 : leviValue (fun _ : E => -(R ^ 2)) z v = 0 := by simp [leviValue, secondReal]
    have hlev : leviValue (fun z : E => ‖z - p‖ ^ 2 - R ^ 2) z v = ‖v‖ ^ 2 := by
      calc
        _ = leviValue (fun z : E => ‖z - p‖ ^ 2) z v := by
          simpa only [sub_eq_add_neg, hz0, add_zero] using hh
        _ = ‖v‖ ^ 2 := leviValue_norm_sub_sq p z v
    change 0 ≤ leviValue (fun z : E => τ * (‖z - p‖ ^ 2 - R ^ 2)) z v
    rw [leviValue_const_mul τ hbase.contDiffAt, hlev]
    exact mul_nonneg hτ.le (sq_nonneg _)
  · intro z y m hy
    rcases hy with ⟨hy, rfl⟩ | ⟨hy, rfl⟩
    · simpa using hfirst z y (hF hy)
    · exact hsecond z y hy

end KahlerExtension
