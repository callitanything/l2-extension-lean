module

public import KahlerExtension.Foundations.AffineSection.Affine
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# An open ball on a translated subspace

When the open section is nonempty, the closed section and the
sphere have the same center and radius as the open section.
This supplies the geometry of Proposition 4.1 used in Lemma 6.1.
-/

public section

noncomputable section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- If the translate `a + P` meets the open ball of center `p` and radius `r`, then there are a
center `x` in `P` and a radius ρ > 0 such that the sections of the open ball, the closed ball and
the sphere are the open ball, the closed ball and the sphere of center `x` and radius ρ. -/
theorem section_ball (P : Submodule ℂ E) (a p : E) {r : ℝ}
    (hne : (sectionMap a P.subtypeₗᵢ ⁻¹' ball p r).Nonempty) :
    ∃ x : P, ∃ ρ : ℝ, 0 < ρ ∧
      sectionMap a P.subtypeₗᵢ ⁻¹' ball p r = ball x ρ ∧
      sectionMap a P.subtypeₗᵢ ⁻¹' closedBall p r = closedBall x ρ ∧
      sectionMap a P.subtypeₗᵢ ⁻¹' sphere p r = sphere x ρ := by
  let x : P := P.orthogonalProjectionOnto (p - a)
  let d : E := p - a - (x : E)
  have horth (z : P) : ⟪-d, (z : E) - (x : E)⟫_ℂ = 0 := by
    have hh := P.starProjection_inner_eq_zero (p - a) ((z : E) - (x : E))
      (P.sub_mem z.property x.property)
    change ⟪d, (z : E) - (x : E)⟫_ℂ = 0 at hh
    simp [hh]
  have hdist (z : P) : dist (sectionMap a P.subtypeₗᵢ z) p ^ 2 =
      ‖d‖ ^ 2 + dist z x ^ 2 := by
    have hv : sectionMap a P.subtypeₗᵢ z - p = -d + ((z : E) - (x : E)) := by
      dsimp [sectionMap, d]
      abel
    rw [dist_eq_norm, hv]
    simp only [pow_two]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth z)]
    simp [dist_eq_norm]
  obtain ⟨z, hz⟩ := hne
  have hzr : dist (sectionMap a P.subtypeₗᵢ z) p < r := hz
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hzr
  have hpos : 0 < r ^ 2 - ‖d‖ ^ 2 := by
    have hh := hdist z
    nlinarith [sq_nonneg (dist z x), (show 0 ≤ dist (sectionMap a P.subtypeₗᵢ z) p from dist_nonneg)]
  let ρ := Real.sqrt (r ^ 2 - ‖d‖ ^ 2)
  have hρ : 0 < ρ := Real.sqrt_pos.2 hpos
  have hρsq : ρ ^ 2 = r ^ 2 - ‖d‖ ^ 2 := Real.sq_sqrt hpos.le
  refine ⟨x, ρ, hρ, ?_, ?_, ?_⟩
  · ext z
    change dist (sectionMap a P.subtypeₗᵢ z) p < r ↔ dist z x < ρ
    have hh := hdist z
    have hnon₁ : 0 ≤ dist (sectionMap a P.subtypeₗᵢ z) p := dist_nonneg
    have hnon₂ : 0 ≤ dist z x := dist_nonneg
    constructor <;> intro hz <;> nlinarith
  · ext z
    change dist (sectionMap a P.subtypeₗᵢ z) p ≤ r ↔ dist z x ≤ ρ
    have hh := hdist z
    have hnon₁ : 0 ≤ dist (sectionMap a P.subtypeₗᵢ z) p := dist_nonneg
    have hnon₂ : 0 ≤ dist z x := dist_nonneg
    constructor <;> intro hz <;> nlinarith
  · ext z
    change dist (sectionMap a P.subtypeₗᵢ z) p = r ↔ dist z x = ρ
    have hh := hdist z
    have hnon₁ : 0 ≤ dist (sectionMap a P.subtypeₗᵢ z) p := dist_nonneg
    have hnon₂ : 0 ≤ dist z x := dist_nonneg
    constructor <;> intro hz <;> nlinarith

end KahlerExtension
