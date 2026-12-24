module

public import KahlerExtension.Foundations.MongeAmpere.CompareTest
public import KahlerExtension.Foundations.MongeAmpere.SmoothCapacity

/-!
# Levels of the smooth comparison test

For a fixed positive superlevel in Proposition 4.1 shift the contact
function by a smaller positive level. The same constants work for
every choice of the obstacle and the bounded test.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {w g : E → ℝ} {s : ℝ}
  {u : E → ℝ} {p : E} {q : E → ℝ} {t δ : ℝ}

/-- Levels of g = δ (q - 3t + (t / 2) w) - u on the closed ball of radius s, for bounded tests u,
w with δ q ≤ 1/4 on the ball and u ≥ 1/2 on the sphere. The function g is negative on the sphere.
Its positive cube is at least (δ t / 2)³ where q > 7t/2 and u = 0, is at most one everywhere on
the closed ball, and is positive only where q ≥ 5t/2. -/
theorem comparison_levels (hu : IsUnitLeviTest (closedBall p s) u)
    (hw : IsUnitLeviTest (closedBall p s) w) (ht : 0 < t) (hδ : 0 < δ)
    (hq : ∀ z ∈ closedBall p s, δ * q z ≤ 1 / 4)
    (hus : ∀ z ∈ sphere p s, 1 / 2 ≤ u z)
    (hg : ∀ z ∈ closedBall p s, g z = δ * (q z - 3 * t + t / 2 * w z) - u z) :
    (∀ z ∈ sphere p s, g z < 0) ∧
    (∀ z ∈ closedBall p s, 7 * t / 2 < q z → u z = 0 →
      (δ * (t / 2)) ^ 3 ≤ positiveCube (g z)) ∧
    (∀ z ∈ closedBall p s, positiveCube (g z) ≤ 1 ∧
      (0 < positiveCube (g z) → 5 * t / 2 ≤ q z)) := by
  have htw (z : E) (hz : z ∈ closedBall p s) :
      0 ≤ δ * (t / 2) * w z ∧ δ * (t / 2) * w z ≤ δ * (t / 2) := by
    have hwz := (hw.2 z hz).1
    have hcoef : 0 ≤ δ * (t / 2) := by positivity
    constructor
    · exact mul_nonneg hcoef hwz.1
    · nlinarith [mul_le_mul_of_nonneg_left hwz.2 hcoef]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ closedBall p s := sphere_subset_closedBall hz
    have h := htw z hz'
    have hqz := hq z hz'
    have huz := hus z hz
    rw [hg z hz']
    nlinarith
  · intro z hz hqz huz
    have h := htw z hz
    have hgpos : δ * (t / 2) ≤ g z := by
      rw [hg z hz, huz]
      nlinarith
    have hδt : 0 ≤ δ * (t / 2) := by positivity
    unfold positiveCube
    have hm : δ * (t / 2) ≤ max (g z) 0 := le_trans hgpos (le_max_left _ _)
    exact pow_le_pow_left₀ hδt hm 3
  · intro z hz
    have h := htw z hz
    have hu0 := (hu.2 z hz).1.1
    have hqz := hq z hz
    have hgle : g z ≤ 1 := by rw [hg z hz]; nlinarith
    constructor
    · unfold positiveCube
      have hm : max (g z) 0 ≤ 1 := max_le hgle (by norm_num)
      have hm0 : 0 ≤ max (g z) 0 := le_max_right _ _
      simpa using pow_le_pow_left₀ hm0 hm 3
    · intro hp
      have hgp : 0 < g z := by
        by_contra hh
        have hg0 : g z ≤ 0 := le_of_not_gt hh
        simp [positiveCube, max_eq_right hg0] at hp
      rw [hg z hz] at hgp
      nlinarith

end KahlerExtension
