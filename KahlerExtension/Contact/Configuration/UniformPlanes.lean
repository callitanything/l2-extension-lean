module

public import KahlerExtension.Contact.Configuration.FrameOpen
public import KahlerExtension.Contact.Configuration.FramePlane
public import KahlerExtension.Contact.Configuration.ContactBall

/-!
# A uniform lower bound on nearby planes

The compactness argument in Lemma 5.6 gives a single neighborhood
and a single positive constant for an open family of frames.
-/

public section

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {u : E → ℝ} {p w v : E}

/-- If u is C² at `p` with positive Levi form at `p` in every direction a w + b v with (a, b) ≠ 0,
then on some neighborhood of `p` an open family of complex two-planes has a common positive Levi
bound. -/
theorem positive_planes_near (hu : ContDiffAt ℝ 2 u p)
    (hs : ∀ a b : ℂ, a ≠ 0 ∨ b ≠ 0 → 0 < leviValue u p (a • w + b • v)) :
    ∃ V ∈ 𝓝 p, HasPositivePlanes u V := by
  obtain ⟨c, hc, U, hU, hpU, W, hW, hpW, hbound⟩ := frame_open hu hs
  refine ⟨U, hU.mem_nhds hpU, c, hc, W, hW, ⟨(w, v), hpW⟩, ?_⟩
  intro f hf
  exact frame_plane ⟨p, hpU⟩ (fun z hz t ht => hbound z hz f hf t ht)

end KahlerExtension
