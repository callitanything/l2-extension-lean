module

public import KahlerExtension.Foundations.Obstacle.ObstacleBase
public import KahlerExtension.Foundations.Plurisubharmonic.GluedBump

/-!
# A comparison test in a free ball

The test in Lemma 2.2 is strictly below the envelope on the
boundary. Taking the larger of the two functions inside the ball
then gives a global competitor.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {q : E → ℝ} {x : E} {C ρ : ℝ}
  {B : Set (E × ℝ)}

/-- Suppose the envelope is itself a minorant. Let `q` be continuous and plurisubharmonic on the
whole space, satisfy the quadratic constraints on `ball x ρ`, and be strictly less than the
envelope on the sphere of radius `ρ` about `x`. Then `q x` is at most the value of the envelope at
`x`. -/
theorem obstacleEnvelope_compare
    (hu : IsMinorant B C (obstacleEnvelope B C)) (hne : B.Nonempty)
    (hρ : 0 < ρ) (hq : Continuous q) (hp : IsPSHOn (fun z => (q z : EReal)) univ)
    (hc : ∀ z ∈ ball x ρ, ∀ y m, (y, m) ∈ B → q z ≤ m + C * ‖z - y‖ ^ 2)
    (hb : ∀ z ∈ sphere x ρ, q z < obstacleEnvelope B C z) :
    q x ≤ obstacleEnvelope B C x := by
  classical
  let u := obstacleEnvelope B C
  let V : Set E := (closedBall x ρ)ᶜ ∪ {z | q z < u z}
  let g : E → ℝ := fun z => if z ∈ ball x ρ then max (u z) (q z) else u z
  have hgin (z : E) (hz : z ∈ ball x ρ) : g z = max (u z) (q z) := by
    change (if z ∈ ball x ρ then max (u z) (q z) else u z) = _
    split <;> simp_all
  have hgout (z : E) (hz : z ∉ ball x ρ) : g z = u z := by
    change (if z ∈ ball x ρ then max (u z) (q z) else u z) = _
    split <;> simp_all
  have hV : IsOpen V := isClosed_closedBall.isOpen_compl.union (isOpen_lt hq hu.1)
  have hout (z : E) (hz : z ∈ V) : g z = u z := by
    by_cases hzball : z ∈ ball x ρ
    · have hqu : q z < u z := by
        rcases hz with hn | hn
        · exact False.elim (hn (ball_subset_closedBall hzball))
        · exact hn
      rw [hgin z hzball, max_eq_left hqu.le]
    · exact hgout z hzball
  have hcover (z : E) : z ∈ ball x ρ ∨ z ∈ V := by
    by_cases hz : z ∈ ball x ρ
    · exact Or.inl hz
    · right
      by_cases hz' : z ∈ closedBall x ρ
      · right
        apply hb z
        change dist z x = ρ
        have hle : dist z x ≤ ρ := hz'
        have hge : ρ ≤ dist z x := le_of_not_gt hz
        linarith
      · exact Or.inl hz'
  have hgcont : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro z
    rcases hcover z with hz | hz
    · apply (hu.1.max hq).continuousAt.congr
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact (hgin y hy).symm
    · apply hu.1.continuousAt.congr
      filter_upwards [hV.mem_nhds hz] with y hy
      exact (hout y hy).symm
  have hgpsh : IsPSHOn (fun z => (g z : EReal)) univ := by
    apply IsPSHOn.of_local isOpen_univ
    intro z _
    rcases hcover z with hz | hz
    · refine ⟨ball x ρ, isOpen_ball, hz, ?_⟩
      apply ((hu.2.1.mono (subset_univ _)).sup (hp.mono (subset_univ _))).congr
      intro y hy
      change max (u y : EReal) (q y : EReal) = (g y : EReal)
      have hgy : g y = max (u y) (q y) := hgin y hy
      rw [hgy]
      by_cases h : u y ≤ q y
      · simp [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
      · have h' : q y ≤ u y := le_of_not_ge h
        simp [max_eq_left h', max_eq_left (EReal.coe_le_coe_iff.mpr h')]
    · refine ⟨V, hV, hz, ?_⟩
      apply (hu.2.1.mono (subset_univ _)).congr
      intro y hy
      change (u y : EReal) = (g y : EReal)
      rw [hout y hy]
  have hgminor : IsMinorant B C g := by
    refine ⟨hgcont, hgpsh, ?_⟩
    intro z y m hy
    by_cases hz : z ∈ ball x ρ
    · rw [hgin z hz]
      exact max_le (hu.2.2 z y m hy) (hc z hz y m hy)
    · rw [hgout z hz]
      exact hu.2.2 z y m hy
  have hh := hgminor.le_envelope hne x
  have hx : x ∈ ball x ρ := mem_ball_self hρ
  have hgx : q x ≤ g x := by rw [hgin x hx]; exact le_max_right _ _
  exact hgx.trans hh

end KahlerExtension
