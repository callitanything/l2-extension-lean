module

public import KahlerExtension.Contact.PlaneEstimates.Poles
public import KahlerExtension.Foundations.Levi.LocalLevi

/-!
# Restriction of contact data to a plane

The strict Levi lower bound is unchanged because the linear part
is isometric. The boundary set that requires correction is contained
in the pullback of the ambient defect in Lemma 6.1.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {D G U : Set E} {q : E → ℝ}
  {p : E} {r c : ℝ}

/-- Restriction of a contact ball to the translate a + `P`, where q has Levi form at least c |·|²
in the directions of `P`. If the ball and its sphere pull back to a ball and its sphere in `P`,
then this ball lies in the pullback of `U`, and the pullback of q is smooth near it with the same
Levi bound. The points of the sphere outside `D` where q ≥ 0 lie in the pullback of `G \ D`. -/
theorem IsContactBall.pull_contact (P : Submodule ℂ E) (a : E)
    (h : IsContactBall U G p r q)
    (hl : ∀ z ∈ closedBall p r, ∀ v ∈ P, c * ‖v‖ ^ 2 ≤ leviValue q z v)
    {x : P} {ρ : ℝ}
    (hb : sectionMap a P.subtypeₗᵢ ⁻¹' closedBall p r = closedBall x ρ)
    (hs : sectionMap a P.subtypeₗᵢ ⁻¹' sphere p r = sphere x ρ) :
    let L := sectionMap a P.subtypeₗᵢ
    closedBall x ρ ⊆ L ⁻¹' U ∧
    (∀ z ∈ closedBall x ρ, ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (q ∘ L) w) ∧
    (∀ z ∈ closedBall x ρ, ∀ v, c * ‖v‖ ^ 2 ≤ leviValue (q ∘ L) z v) ∧
    {z | z ∈ sphere x ρ ∧ z ∉ L ⁻¹' D ∧ 0 ≤ q (L z)} ⊆ L ⁻¹' (G \ D) := by
  obtain ⟨hp, hpg, hr, hU, hq, hqp, hboundary, hpos⟩ := h
  let L := sectionMap a P.subtypeₗᵢ
  have hL : Continuous L := (sectionMap_isometry a P.subtypeₗᵢ).continuous
  have hLd : ContDiff ℝ ∞ L := by
    dsimp [L, sectionMap]
    exact contDiff_const.add (P.subtypeₗᵢ.toContinuousLinearMap.restrictScalars ℝ).contDiff
  dsimp only
  change closedBall x ρ ⊆ L ⁻¹' U ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply hU
    change z ∈ sectionMap a P.subtypeₗᵢ ⁻¹' closedBall p r
    rw [hb]
    exact hz
  · intro z hz
    have hzball : L z ∈ closedBall p r := by
      change z ∈ sectionMap a P.subtypeₗᵢ ⁻¹' closedBall p r
      rw [hb]
      exact hz
    have he := hL.continuousAt.eventually (hq (L z) hzball)
    filter_upwards [he] with w hw
    exact hw.comp w hLd.contDiffAt
  · intro z hz v
    have hzball : L z ∈ closedBall p r := by
      change z ∈ sectionMap a P.subtypeₗᵢ ⁻¹' closedBall p r
      rw [hb]
      exact hz
    have hzq : ContDiffAt ℝ 2 q (L z) :=
      ((hq (L z) hzball).self_of_nhds).of_le (by simp)
    have he : leviValue (q ∘ L) z v = leviValue q (L z) (v : E) := by
      simpa [L, sectionMap, Function.comp_def] using
        leviValue_affine a P.subtypeₗᵢ.toContinuousLinearMap z v hzq
    rw [he]
    exact hl (L z) hzball (v : E) v.property
  · intro z hz
    have hzsphere : L z ∈ sphere p r := by
      change z ∈ sectionMap a P.subtypeₗᵢ ⁻¹' sphere p r
      rw [hs]
      exact hz.1
    have hzG : L z ∈ G := by
      by_contra hnot
      exact (not_le_of_gt (hboundary (L z) hzsphere hnot)) hz.2.2
    exact ⟨hzG, hz.2.1⟩

end KahlerExtension
