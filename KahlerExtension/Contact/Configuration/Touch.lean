module

public import KahlerExtension.Contact.Configuration.SigmaStrict
public import KahlerExtension.Contact.Configuration.FirstContact
public import KahlerExtension.Contact.Configuration.FrameDual

/-!
# An upper contact on the complement

The contact at the first point in Lemma 5.6 can be expressed
by a smooth function and a strictly positive Levi form on a frame.
The upper bound holds on the complement near that point.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {D G : Set E}

/-- Let `G` be a bounded open set with nonempty complement that is not pseudoconvex, with a
division identity at every point outside the closure of `D`. Then some point `p` outside `G` in
the interior of the closure of `D` has a function u, smooth near `p`, with u(p) = 0 and u ≤ 0 at
the points outside `G` near `p`, and with positive Levi form at `p` in every direction a w + b v
with (a, b) ≠ 0, for two suitable vectors w and v. -/
theorem contact_touch (hG : IsOpen G) (hne : Gᶜ.Nonempty)
    (hb : Bornology.IsBounded G) (hn : ¬ IsPseudoconvex G)
    (hdiv : ∀ y ∉ closure D, HasDivisionAt G y) :
    ∃ p ∈ interior (closure D), p ∉ G ∧ ∃ u : E → ℝ, u p = 0 ∧
      (∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ u z ∧ (z ∉ G → u z ≤ 0)) ∧
      ∃ w v : E, ∀ a b : ℂ, a ≠ 0 ∨ b ≠ 0 → 0 < leviValue u p (a • w + b • v) := by
  obtain ⟨x, w, p, g, ε, τ, hw, hg, hε, hτ, hd, hm, hpint, hpG, hdist, htrans⟩ :=
    first_contact hG hne hb hn hdiv
  have hp : p - (x + τ • w) ≠ 0 := by
    intro hh
    apply htrans
    rw [hh]
    exact Submodule.zero_mem _
  obtain ⟨L, hLw, hLu⟩ := frame_coordinate hw htrans
  let σ : E → ℝ := contactSigma x w p g ε (contactDefect G x w g ε τ) τ L
  have hzero : σ p = 0 := contactSigma_zero hdist
  have hsmooth : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ σ z := contactSigma_smooth hg hp ε _ L
  have hnonpos : ∀ᶠ z in 𝓝 p, z ∉ G → σ z ≤ 0 :=
    contactSigma_nonpos hG hne hτ hd hm p L
  have hnear : ∀ᶠ z in 𝓝 p, -1 < σ z := by
    have hc : ContinuousAt σ p := hsmooth.self_of_nhds.continuousAt
    apply hc (isOpen_Ioi.mem_nhds ?_)
    simp [hzero]
  refine ⟨p, hpint, hpG, (fun z => σ z + σ z ^ 2), ?_, ?_, w,
    p - (x + τ • w), ?_⟩
  · simp [hzero]
  · filter_upwards [hsmooth, hnonpos, hnear] with z hsz hnz hlt
    refine ⟨hsz.add (hsz.pow 2), ?_⟩
    intro hzG
    have hh := hnz hzG
    nlinarith
  · intro a b hab
    exact contactSigma_strict hg hp hLw hLu hε hzero a b hab

end KahlerExtension
