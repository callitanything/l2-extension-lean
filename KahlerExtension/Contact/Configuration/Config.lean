module

public import KahlerExtension.Contact.Configuration.Touch
public import KahlerExtension.Contact.Configuration.Trim
public import KahlerExtension.Contact.Configuration.BumpMargin

/-!
# A contact ball if pseudoconvexity fails

The variant of Lemma 5.6 that assumes exterior division: `G` has a division identity at
every point outside the closure of `D`. Each selected plane has complex
dimension two. The lower bound is uniform in the point and plane.
-/

public section

noncomputable section

open Set Metric Topology Filter

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {D G : Set E}

/-- Let `G` be a bounded open set with nonempty complement that is not pseudoconvex, and suppose
that `G` has a division identity at every point outside the closure of `D`. Then there is a
contact ball for `G` inside the interior of the closure of `D`. For `D = univ` the division
hypothesis is vacuous. -/
theorem exists_contact_ball (hG : IsOpen G) (hne : Gᶜ.Nonempty)
    (hb : Bornology.IsBounded G) (hn : ¬ IsPseudoconvex G)
    (hdiv : ∀ y ∉ closure D, HasDivisionAt G y) :
    ∃ (p : E) (r : ℝ) (q : E → ℝ), IsContactBall (interior (closure D)) G p r q := by
  obtain ⟨p, hp, hpG, u, hu0, husmooth, w, v, hpos⟩ :=
    contact_touch hG hne hb hn hdiv
  obtain ⟨r, hr, hsub, hsmooth, hboundary, hplanes⟩ :=
    trim_contact (isOpen_interior.mem_nhds hp) husmooth hpos
  obtain ⟨q, hq⟩ := hplanes.contact_ball hpG hr hsub hsmooth hu0 hboundary
  exact ⟨p, r, q, hq⟩

end KahlerExtension
