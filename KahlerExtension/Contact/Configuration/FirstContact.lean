module

public import KahlerExtension.Contact.Configuration.DiscWitness
public import KahlerExtension.Contact.Configuration.Transverse
public import KahlerExtension.Contact.Configuration.TubeAvoid

/-!
# The first point of contact

From the failure of pseudoconvexity and exterior division,
obtain a transverse nearest point in the interior of the closure.
This is used in the variant of Lemma 5.6 with exterior division.
-/

public section

noncomputable section

open Set Metric Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {D G : Set E}

/-- Let `G` be a bounded open set with nonempty complement that is not pseudoconvex, with a
division identity at every point outside the closure of `D`. Then there are a closed affine disc z
↦ x + z w in `G`, an entire function g, a number ε > 0 and a point τ of the open unit disc at
which `contactDefect` attains its maximum over the closed disc. Some point `p` of the complement
of `G` nearest to x + τ w lies in the interior of the closure of `D`, and p - (x + τ w) is not a
complex multiple of w. -/
theorem first_contact (hG : IsOpen G) (hne : Gᶜ.Nonempty)
    (hb : Bornology.IsBounded G) (hn : ¬ IsPseudoconvex G)
    (hdiv : ∀ y ∉ closure D, HasDivisionAt G y) :
    ∃ (x w p : E) (g : ℂ → ℂ) (ε : ℝ) (τ : ℂ),
      w ≠ 0 ∧ Differentiable ℂ g ∧ 0 < ε ∧ ‖τ‖ < 1 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → x + z • w ∈ G) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → contactDefect G x w g ε z ≤ contactDefect G x w g ε τ) ∧
      p ∈ interior (closure D) ∧ p ∉ G ∧
      ‖p - (x + τ • w)‖ = infDist (x + τ • w) Gᶜ ∧
      p - (x + τ • w) ∉ Submodule.span ℂ ({w} : Set E) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨x, w, g, hw, hg, hd, hboundary, hgap⟩ := contact_disc hG hne hb hn
  obtain ⟨ε, τ, hε, hτ, hlarge, hmax⟩ :=
    contact_maximum hG hne hg.continuous hd hboundary hgap
  obtain ⟨p, hp, hpdist⟩ := hG.isClosed_compl.exists_infDist_eq_dist hne (x + τ • w)
  have hpnot : p ∉ G := hp
  have hdτ : x + τ • w ∈ G := hd τ hτ.le
  have hrad := contact_radius hG hne hε hτ hdτ hlarge
  have hdist : ‖p - (x + τ • w)‖ = infDist (x + τ • w) Gᶜ := by
    simpa [dist_comm, dist_eq_norm] using hpdist.symm
  have hpball : p ∈ ball (x + τ • w) ‖Complex.exp (-g τ)‖ := by
    rw [mem_ball, dist_eq_norm, hdist]
    exact hrad
  have hpint := tube_in_interior hG hne hdiv hg hd hboundary hτ hpball
  have hh : Differentiable ℂ (fun z => Complex.exp (-g z)) := by fun_prop
  have hbnd : ∀ z : ℂ, ‖z‖ = 1 → ‖Complex.exp (-g z)‖ ≤ ‖p - (x + z • w)‖ := by
    intro z hz
    exact boundary_radius hG hne (hd z (le_of_eq hz)) (hboundary z hz) hpnot
  have hlt : ‖p - (x + τ • w)‖ < ‖Complex.exp (-g τ)‖ := by
    rw [hdist]
    exact hrad
  have htrans := tube_transverse hh hd hpnot hbnd hτ hlt
  exact ⟨x, w, p, g, ε, τ, hw, hg, hε, hτ, hd, hmax, hpint, hpnot, hdist, htrans⟩

end KahlerExtension
