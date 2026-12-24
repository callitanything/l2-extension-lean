module

public import KahlerExtension.Foundations.Obstacle.FreeComparison
public import KahlerExtension.Foundations.Levi.LeviMinimum
public import KahlerExtension.Foundations.Levi.LeviRules

/-!
# A strictly positive Levi form prevents an interior maximum

For Lemma 2.2 this bounds the perturbation of a second order
model by one throughout the test ball.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {a : E}
  {q : E → ℝ} {x : E} {ρ : ℝ} {v : E}

/-- Let `q` be of class `C²`. If, for one fixed direction `v`, its Levi form is strictly positive
on `ball x ρ`, and `q ≤ 1` on the sphere, then `q ≤ 1` on the ball. -/
theorem strict_levi_ball_bound (hq : ContDiff ℝ 2 q)
    (hp : ∀ z ∈ ball x ρ, 0 < leviValue q z v)
    (hb : ∀ z ∈ sphere x ρ, q z ≤ 1) :
    ∀ z ∈ ball x ρ, q z ≤ 1 := by
  intro z hz
  by_contra hn
  have hρ : 0 < ρ := lt_of_le_of_lt (dist_nonneg) (show dist z x < ρ from hz)
  have hne : (closedBall x ρ).Nonempty := ⟨x, mem_closedBall_self hρ.le⟩
  obtain ⟨y, hy, hymax⟩ := (isCompact_closedBall x ρ).exists_isMaxOn hne hq.continuous.continuousOn
  have hyval : 1 < q y := lt_of_not_ge hn |>.trans_le (hymax (ball_subset_closedBall hz))
  have hyball : y ∈ ball x ρ := by
    by_contra hnot
    have hdist : dist y x = ρ := le_antisymm hy (le_of_not_gt hnot)
    have hys : y ∈ sphere x ρ := hdist
    linarith [hb y hys]
  have hmin : ∀ᶠ z in 𝓝 y, -q y ≤ -q z := by
    filter_upwards [isOpen_ball.mem_nhds hyball] with z hz
    have hh : q z ≤ q y := hymax (ball_subset_closedBall hz)
    linarith
  have hnlev := leviValue_nonneg_at_min (f := fun z => -q z) hq.neg.contDiffAt hmin v
  have heq : leviValue (fun z => -q z) y v = -leviValue q y v := by
    simpa using leviValue_const_mul (p := y) (-1 : ℝ) hq.contDiffAt v
  rw [heq] at hnlev
  linarith [hp y hyball]

end KahlerExtension
