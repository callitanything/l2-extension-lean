module

public import KahlerExtension.Foundations.Weak.ConnectedIdentity
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# Holomorphic functions in projection charts

In Lemma 6.4 the projection is a local homeomorphism. Use its
local coordinates to express holomorphicity and the identity theorem.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric

namespace KahlerExtension

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {π : X → E} {F H : X → ℂ}

/-- Local holomorphic factorization through the given projection. -/
def HolomorphicOver (π : X → E) (F : X → ℂ) : Prop :=
  ∀ x, ∃ (U : Set E) (f : E → ℂ), IsOpen U ∧ π x ∈ U ∧
    DifferentiableOn ℂ f U ∧ F =ᶠ[𝓝 x] f ∘ π

/-- The identity theorem over a local homeomorphism π from a connected space. Two functions that
are holomorphic in the coordinates given by π and agree on a nonempty open set are equal. -/
theorem HolomorphicOver.eq_of_open [PreconnectedSpace X] (hπ : IsLocalHomeomorph π)
    (hF : HolomorphicOver π F) (hH : HolomorphicOver π H)
    {V : Set X} (hV : IsOpen V) (hne : V.Nonempty) (he : EqOn F H V) :
    F = H := by
  let A : Set X := {x | F =ᶠ[𝓝 x] H}
  have hA : IsOpen A := isOpen_setOfPred_eventually_nhds
  have hAne : A.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, Filter.mem_of_superset (hV.mem_nhds hx) he⟩
  have hclosed : IsClosed A := by
    apply closure_subset_iff_isClosed.mp
    intro x hx
    obtain ⟨U, f, hU, hxU, hf, hFe⟩ := hF x
    obtain ⟨W, g, hW, hxW, hg, hHe⟩ := hH x
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (hU.inter hW) (π x) ⟨hxU, hxW⟩
    have hball : π ⁻¹' ball (π x) r ∈ 𝓝 x := hπ.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
    obtain ⟨O, hOsub, hO, hxO⟩ := mem_nhds_iff.mp (hFe.and (hHe.and hball))
    obtain ⟨y, hyO, hyA⟩ := (_root_.mem_closure_iff.mp hx) O hO hxO
    let J := π '' (O ∩ A)
    have hJ : IsOpen J := hπ.isOpenMap _ (hO.inter hA)
    have hJne : J.Nonempty := ⟨π y, ⟨y, ⟨hyO, hyA⟩, rfl⟩⟩
    have hJsub : J ⊆ ball (π x) r := by
      rintro q ⟨p, hp, rfl⟩
      exact (hOsub hp.1).2.2
    have hJagree : EqOn f g J := by
      rintro q ⟨p, hp, rfl⟩
      have hpFG : F p = H p := hp.2.self_of_nhds
      exact ((hOsub hp.1).1).symm.trans (hpFG.trans (hOsub hp.1).2.1)
    have hfg : EqOn f g (ball (π x) r) :=
      eqOn_of_agreement_open isOpen_ball (convex_ball _ _).isPreconnected
        (hf.mono (hrsub.trans inter_subset_left)) (hg.mono (hrsub.trans inter_subset_right))
        hJ hJne hJsub hJagree
    apply Filter.mem_of_superset (hO.mem_nhds hxO)
    intro p hp
    have hp' := hOsub hp
    exact hp'.1.trans ((hfg hp'.2.2).trans hp'.2.1.symm)
  have hall : (univ : Set X) ⊆ A := by
    apply isPreconnected_univ.subset_isClopen ⟨hclosed, hA⟩
    obtain ⟨y, hy⟩ := hAne
    exact ⟨y, mem_univ _, hy⟩
  funext x
  have hx : x ∈ A := hall (mem_univ _)
  exact hx.self_of_nhds

end KahlerExtension
