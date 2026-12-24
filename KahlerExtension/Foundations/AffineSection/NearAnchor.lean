module

public import KahlerExtension.Foundations.AffineSection.Affine
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Interior centers at a smaller scale

In the planar application of Lemma 3.3, the point under
consideration must lie strictly inside the smallest of the
concentric balls. The same choice suffices in Lemma 7.1.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {D U : Set E} {S : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- Let `U` and `D` be open, and let `s` be a point of an affine section that is mapped into `U` and
lies in the closure of the section of `D`. Then there are a center `y` in the section and radii
0 < r ≤ R ≤ 1 with |s - y| < R/8 such that, around the image of `y` in `E`, the closed ball of
radius 6R lies in `U` and the closed ball of radius 3r lies in `D`. -/
theorem near_anchor (hU : IsOpen U) (hD : IsOpen D)
    (a : E) (L : S →ₗᵢ[ℂ] E) {s : S} (hsU : sectionMap a L s ∈ U)
    (hsD : s ∈ closure (sectionMap a L ⁻¹' D)) :
    ∃ y : S, ∃ R r : ℝ, 0 < r ∧ r ≤ R ∧ R ≤ 1 ∧
      dist s y < R / 8 ∧ closedBall (sectionMap a L y) (6 * R) ⊆ U ∧
      closedBall (sectionMap a L y) (3 * r) ⊆ D := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU (sectionMap a L s) hsU
  let R : ℝ := min 1 (ε / 14)
  have hR : 0 < R := by dsimp [R]; positivity
  have hRone : R ≤ 1 := min_le_left _ _
  have hRε : R ≤ ε / 14 := min_le_right _ _
  obtain ⟨y, hyD, hsy⟩ := Metric.mem_closure_iff.mp hsD (R / 8) (by positivity)
  obtain ⟨d, hd, hdD⟩ := Metric.isOpen_iff.mp hD (sectionMap a L y) hyD
  let r : ℝ := min (R / 2) (d / 4)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r ≤ R := by dsimp [r]; have := min_le_left (R / 2) (d / 4); linarith
  have hrd : 3 * r < d := by dsimp [r]; have := min_le_right (R / 2) (d / 4); linarith
  refine ⟨y, R, r, hr, hrR, hRone, hsy, ?_, ?_⟩
  · intro z hz
    apply hεU
    have hdist : dist (sectionMap a L y) (sectionMap a L s) < R / 8 := by
      rw [(sectionMap_isometry a L).dist_eq]
      simpa [dist_comm] using hsy
    have htri := dist_triangle z (sectionMap a L y) (sectionMap a L s)
    have hz' : dist z (sectionMap a L y) ≤ 6 * R := hz
    change dist z (sectionMap a L s) < ε
    linarith
  · exact (closedBall_subset_ball hrd).trans hdD

end KahlerExtension
