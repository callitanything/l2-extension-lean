module

public import KahlerExtension.Foundations.AffineSection.NearAnchor

/-!
# Choosing the center on the section

For Lemma 7.1 the section need meet the domain only near the
base point. The small anchor radius may depend on that interior point.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {D U : Set E} {S : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- Let s be a parameter whose point on the affine section lies in the open set `U`, and suppose
that s is in the closure of the section of the open set `D`. Then there are a parameter y and
radii 0 < r ≤ R with |s - y| < R such that the closed balls of radius 6 R and 3 r about the point
of the section with parameter y lie in `U` and in `D`. -/
theorem section_anchor (hU : IsOpen U) (hD : IsOpen D)
    (a : E) (L : S →ₗᵢ[ℂ] E) {s : S} (hsU : sectionMap a L s ∈ U)
    (hsD : s ∈ closure (sectionMap a L ⁻¹' D)) :
    ∃ y : S, ∃ R r : ℝ, 0 < r ∧ r ≤ R ∧
      dist s y < R ∧ closedBall (sectionMap a L y) (6 * R) ⊆ U ∧
      closedBall (sectionMap a L y) (3 * r) ⊆ D := by
  obtain ⟨y, R, r, hr, hrR, _, hy, hU', hD'⟩ := near_anchor hU hD a L hsU hsD
  exact ⟨y, R, r, hr, hrR, by linarith, hU', hD'⟩

end KahlerExtension
