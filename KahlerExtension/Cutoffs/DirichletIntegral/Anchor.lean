module

public import KahlerExtension.Foundations.MongeAmpere.RadialCut
public import KahlerExtension.Foundations.AffineSection.Volume

/-!
# A fixed neighborhood and an interior anchor

Choose the geometry of the local integrability argument of Lemma
3.4(b) before the weight or any of its contractions.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {D N : Set E} {x : E}

/-- For x in the closure of the open set D and a neighborhood N of x, there are a point y and one
radius r > 0 such that the closed r-ball about y lies in D, and the closed r-balls about all
points of the segment from y to x lie in N. -/
theorem anchor_segment (hD : IsOpen D) (hx : x ∈ closure D) (hN : N ∈ 𝓝 x) :
    ∃ y : E, ∃ r : ℝ, 0 < r ∧ closedBall y r ⊆ D ∧
      closedBall x r ⊆ N ∧
      ∀ t ∈ Icc (0 : ℝ) 1, closedBall (y + t • (x - y)) r ⊆ N := by
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.mp hN
  obtain ⟨y, hyD, hyx⟩ := Metric.mem_closure_iff.mp hx (ε / 4) (by positivity)
  obtain ⟨d, hd, hdD⟩ := Metric.isOpen_iff.mp hD y hyD
  let r := min (d / 2) (ε / 4)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrd : r < d := by dsimp [r]; have := min_le_left (d / 2) (ε / 4); linarith
  have hrε : r ≤ ε / 4 := min_le_right _ _
  refine ⟨y, r, hr, ?_, ?_, ?_⟩
  · exact (closedBall_subset_ball hrd).trans hdD
  · intro z hz
    apply hεN
    simp only [mem_ball, mem_closedBall] at *
    linarith
  · intro t ht z hz
    apply hεN
    have ht0 : 0 ≤ 1 - t := by linarith [ht.2]
    have ht1 : 1 - t ≤ 1 := by linarith [ht.1]
    have hcenter : dist (y + t • (x - y)) x ≤ dist y x := by
      rw [dist_eq_norm, dist_eq_norm]
      have he : y + t • (x - y) - x = (1 - t) • (y - x) := by module
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1
    have htri := dist_triangle z (y + t • (x - y)) x
    have hz' : dist z (y + t • (x - y)) ≤ r := hz
    have hyx' : dist y x < ε / 4 := by simpa [dist_comm] using hyx
    change dist z x < ε
    linarith

end KahlerExtension
