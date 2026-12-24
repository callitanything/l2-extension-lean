module

public import KahlerExtension.Foundations.Weak.Identity

/-!
# Uniqueness on connected open sets

For the division identity in Lemma 6.4 use a ball around each point
to show that local equality persists in a neighborhood of every limit
point of the set of local equality.
-/

public section

noncomputable section

open Set Filter Topology Metric

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {D U : Set E} {f g : E → ℂ}

/-- Two holomorphic functions on a connected open set that agree on a nonempty open subset agree
on the whole set. -/
theorem eqOn_of_agreement_open (hD : IsOpen D) (hc : IsPreconnected D)
    (hf : DifferentiableOn ℂ f D) (hg : DifferentiableOn ℂ g D)
    (hU : IsOpen U) (hne : U.Nonempty) (hs : U ⊆ D) (he : EqOn f g U) :
    EqOn f g D := by
  let A : Set E := {x | f =ᶠ[𝓝 x] g}
  have hA : IsOpen A := isOpen_setOfPred_eventually_nhds
  have hnon : (D ∩ A).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hs hx, ?_⟩
    exact Filter.mem_of_superset (hU.mem_nhds hx) he
  have hclosure : closure A ∩ D ⊆ A := by
    intro x hx
    obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.mp hD x hx.2
    obtain ⟨y, hyA, hyx⟩ := Metric.mem_closure_iff.mp hx.1 r hr
    have hyball : y ∈ ball x r := by simpa [mem_ball, dist_comm] using hyx
    have heq : EqOn f g (ball x r) :=
      eqOn_of_eventuallyEq_convex isOpen_ball (convex_ball x r) hyball
        (hf.mono hrD) (hg.mono hrD) hyA
    exact Filter.mem_of_superset (ball_mem_nhds x hr) heq
  have hsub := hc.subset_of_closure_inter_subset hA hnon hclosure
  intro x hx
  exact (hsub hx).self_of_nhds

end KahlerExtension
