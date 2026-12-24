module

public import KahlerExtension.Foundations.MongeAmpere.SmoothCapacity
public import KahlerExtension.Localization.Window
public import KahlerExtension.Foundations.Levi.LeviRules

/-!
# A test with separated levels

Proposition 4.1 uses strict separation between the protected set and
the tested compact. Only the smaller closed ball enters this calculation.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {w : E → ℝ} {s : ℝ} {u : E → ℝ} {p : E} {r : ℝ} {q : E → ℝ} {δ : ℝ}

/-- Let 0 < s < r, let q be C² with nonnegative Levi form on the r-ball, and let u, w be bounded
tests on the closed s-ball. For δ > 0 and real t there is a C² function g on E that equals δ
(q - 3t + (t / 2) w) - u on the closed s-ball and satisfies there δ (t / 2)
`leviValue w z v` ≤ `leviValue g z v` + `leviValue u z v` for all v. -/
theorem comparison_shift (hs : 0 < s) (hsr : s < r)
    (hq : ∀ z ∈ ball p r, ContDiffAt ℝ 2 q z)
    (hl : ∀ z ∈ ball p r, ∀ v, 0 ≤ leviValue q z v)
    (hu : IsUnitLeviTest (closedBall p s) u) (hw : IsUnitLeviTest (closedBall p s) w)
    (hδ : 0 < δ) (t : ℝ) :
    ∃ g : E → ℝ, ContDiff ℝ 2 g ∧
      (∀ z ∈ closedBall p s, g z = δ * (q z - 3 * t + t / 2 * w z) - u z) ∧
      ∀ z ∈ closedBall p s, ∀ v,
        δ * (t / 2) * leviValue w z v ≤ leviValue g z v + leviValue u z v := by
  have hr : 0 < r := hs.trans hsr
  obtain ⟨Q, hQ, hQeq⟩ := smooth_window hr (isCompact_closedBall p s)
    (closedBall_subset_ball hsr) hq
  let g : E → ℝ := fun z => (δ * Q z + (δ * (t / 2)) * w z) + ((-1 : ℝ) * u z + (-3 * δ * t))
  have hu2 : ContDiff ℝ 2 u := hu.1.of_le (by simp)
  have hw2 : ContDiff ℝ 2 w := hw.1.of_le (by simp)
  have hg : ContDiff ℝ 2 g :=
    ((contDiff_const.mul hQ).add (contDiff_const.mul hw2)).add
      ((contDiff_const.mul hu2).add contDiff_const)
  refine ⟨g, hg, ?_, ?_⟩
  · intro z hz
    dsimp [g]
    rw [(hQeq z hz).1]
    ring
  · intro z hz v
    have he : leviValue g z v = δ * leviValue Q z v +
        (δ * (t / 2)) * leviValue w z v - leviValue u z v := by
      dsimp [g]
      rw [leviValue_add ((contDiff_const.mul hQ).add (contDiff_const.mul hw2)).contDiffAt
        ((contDiff_const.mul hu2).add contDiff_const).contDiffAt,
        leviValue_add (contDiff_const.mul hQ).contDiffAt (contDiff_const.mul hw2).contDiffAt,
        leviValue_add (contDiff_const.mul hu2).contDiffAt contDiffAt_const,
        leviValue_const_mul δ hQ.contDiffAt, leviValue_const_mul (δ * (t / 2)) hw2.contDiffAt,
        leviValue_const_mul (-1) hu2.contDiffAt, leviValue_const]
      ring
    rw [he, (hQeq z hz).2 v]
    have hq0 := hl z (closedBall_subset_ball hsr hz) v
    nlinarith

end KahlerExtension
