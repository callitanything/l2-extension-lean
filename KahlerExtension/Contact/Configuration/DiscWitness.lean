module

public import KahlerExtension.Contact.Configuration.BoundaryApprox
public import KahlerExtension.Contact.Configuration.LogDistance
public import KahlerExtension.Foundations.Plurisubharmonic.MeanFailure

/-!
# A disc detecting failure of pseudoconvexity

The first step in Lemma 5.6 uses a real-valued exhaustion and
an entire majorant on the boundary of one closed disc.
-/

public section

noncomputable section

open Set Metric Filter Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Set E}

/-- Let `G` be a bounded open set with nonempty complement that is not pseudoconvex. Then there
are a closed affine disc z ↦ x + z w in `G` with w ≠ 0 and an entire function g such that -log
dist(·, Gᶜ) is less than Re g on the boundary of the disc and greater than Re g(0) at the center.
-/
theorem contact_disc [ProperSpace E] (hG : IsOpen G) (hne : Gᶜ.Nonempty)
    (hb : Bornology.IsBounded G) (hn : ¬ IsPseudoconvex G) :
    ∃ (x w : E) (g : ℂ → ℂ), w ≠ 0 ∧ Differentiable ℂ g ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → x + z • w ∈ G) ∧
      (∀ z : ℂ, ‖z‖ = 1 → logBarrier G (x + z • w) < (g z).re) ∧
      (g 0).re < logBarrier G x := by
  have hcont := continuousOn_logBarrier hG hne
  obtain ⟨x, w, hw, hd, hbad⟩ := exists_bad_disc hcont (logBarrier_not_psh hG hne hb hn)
  let b : Circle → ℝ := fun a => logBarrier G (x + (a : ℂ) • w)
  have hbcont : Continuous b := by
    have hco : ContinuousOn (fun a : ℂ => logBarrier G (x + a • w)) (closedBall 0 1) := by
      apply hcont.comp (by fun_prop)
      intro z hz
      exact hd z (by simpa [mem_closedBall, dist_zero_right] using hz)
    have hh : ContinuousOn b univ :=
      hco.comp continuous_subtypeVal.continuousOn (fun a _ => by simp [mem_closedBall, dist_zero_right])
    exact continuousOn_univ.mp hh
  obtain ⟨g, hg, hgb, hg0⟩ := circle_majorant b hbcont hbad
  refine ⟨x, w, g, hw, hg, hd, ?_, hg0⟩
  intro z hz
  let a : Circle := ⟨z, by simpa [Submonoid.unitSphere] using hz⟩
  exact hgb a

end KahlerExtension
