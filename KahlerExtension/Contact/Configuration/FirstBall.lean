module

public import KahlerExtension.Contact.Configuration.Config

/-!
# Contact before determining the location of the center

The geometric construction of Lemma 5.6 works on the entire
space if no conclusion regarding the interior of the closure
is imposed on the center.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {D : Set E}

/-- For a bounded open set `D` in positive dimension that is not pseudoconvex there is a contact
ball for `D`. Its center `p` lies outside `D`, and nothing is asserted about its position relative
to the closure of `D`. -/
theorem exists_unrestricted_contact [Nontrivial E] (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (hn : ¬ IsPseudoconvex D) :
    ∃ p r q, IsContactBall univ D p r q := by
  have hne : Dᶜ.Nonempty := by
    by_contra hnD
    have hDall : D = univ := by
      apply Set.eq_univ_iff_forall.mpr
      intro z
      by_contra hz
      exact hnD ⟨z, hz⟩
    have huniv : Bornology.IsBounded (univ : Set E) := by simpa [hDall] using hb
    exact NormedSpace.unbounded_univ ℂ E huniv
  have hh := exists_contact_ball (D := (univ : Set E)) hD hne hb hn (by simp)
  simpa using hh

end KahlerExtension
