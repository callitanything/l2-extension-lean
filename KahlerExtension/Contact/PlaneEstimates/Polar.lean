module

public import KahlerExtension.Contact.PlaneEstimates.SmoothPole
public import KahlerExtension.Contact.PlaneEstimates.CommonPlane

/-!
# The positive part of the defect on the plane

Use (5.1) for the full complement, including
points outside the interior of the closure. On a contact ball as
in Lemma 5.6 this agrees with (6.3) and gives both smooth-form
estimates in Lemma 6.1.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
  {D G U : Set E} {q : E → ℝ} {p : E} {r : ℝ}

/-- Pluripolarity of the missing set where the contact function is positive.
The exceptional translates may depend on the direction. -/
def HasPolarContactSections (D : Set E) (p : E) (r : ℝ) (q : E → ℝ) : Prop :=
  ∀ P : Submodule ℂ E, Module.finrank ℂ P = 2 →
    (∃ c : ℝ, 0 < c ∧ ∀ z ∈ closedBall p r, ∀ v ∈ P, c * ‖v‖ ^ 2 ≤ leviValue q z v) →
    ∀ᵐ y ∂complexVolume ↥(Pᗮ),
      let L := sectionMap y.val P.subtypeₗᵢ
      IsPluripolar {z | L z ∈ ball p r ∧ L z ∉ D ∧ 0 < q (L z)}

/-- On a contact ball, pluripolarity of the missing positive part on almost every translate, as in
`HasPolarContactSections`, gives the normalized smooth poles `HasContactPoles`. -/
theorem IsContactBall.normalized_poles (h : IsContactBall U G p r q)
    (hD : IsOpen D) (hp : HasPolarContactSections D p r q) :
    HasContactPoles D p r q := by
  intro P hP hlev
  filter_upwards [hp P hP hlev] with y hy
  intro L
  have hL : Continuous L := (sectionMap_isometry _ _).continuous
  intro S hS hsub t ht
  have hq : ContinuousOn (q ∘ L) S := by
    intro z hz
    have hd := (h.2.2.2.2.1 (L z) (ball_subset_closedBall (hsub hz))).self_of_nhds
    exact (hd.continuousAt.comp (hL.continuousAt)).continuousWithinAt
  have hc : IsCompact (S ∩ {z | t ≤ q (L z)}) :=
    hS.of_isClosed_subset (hq.preimage_isClosed_of_isClosed hS.isClosed isClosed_Ici)
      inter_subset_left
  apply IsPluripolar.planePoles _ hS (hc.diff (hD.preimage hL)) (fun _ hz => hz.1.1)
  exact hy.mono fun _ hz => ⟨hsub hz.1.1, hz.2, ht.trans_le hz.1.2⟩

/-- On a contact ball with open sets `G` and `D`, pluripolarity of the missing positive part on
almost every translate gives an open neighborhood of the center on which the smooth estimates
`HasSmoothContactEstimates` hold. -/
theorem IsContactBall.smooth_estimates_of_polar (h : IsContactBall U G p r q)
    (hG : IsOpen G) (hD : IsOpen D) (hp : HasPolarContactSections D p r q) :
    ∃ N, IsOpen N ∧ p ∈ N ∧ HasSmoothContactEstimates D N G := by
  exact h.smooth_estimates hG hD (h.normalized_poles hD hp)

end KahlerExtension
