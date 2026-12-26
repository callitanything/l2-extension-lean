module

public import OTConverse.Basic.Properties
public import KahlerExtension.Envelope.PSHComparison
import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviProblem

/-!
# From maximal continuation to pseudoconvexity

We apply the implication from domains of holomorphy to pseudoconvexity
in the five-way equivalence of PaperLib, using finite-dimensional coordinates.
-/

@[expose] public section

noncomputable section

open Set Module KahlerExtension

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {G W V : Set E}

/-- Every holomorphic function on a set admits a holomorphic continuation
to the target agreeing on the indicated patch. -/
def ContinuesFrom (G W V : Set E) : Prop :=
  ∀ f : E → ℂ, DifferentiableOn ℂ f G →
    ∃ F : E → ℂ, DifferentiableOn ℂ F V ∧ EqOn F f W

/-- A simultaneous continuation space that cannot be further enlarged
from any open patch is pseudoconvex. -/
theorem pseudoconvex_of_maximal [FiniteDimensional ℂ E] (hG : IsOpen G)
    (hm : ∀ W V : Set E, IsOpen W → IsOpen V → W.Nonempty → W ⊆ G ∩ V →
      IsConnected V → ContinuesFrom G W V → V ⊆ G) : IsPseudoconvex G := by
  have hd : Complex.IsDomainOfHolomorphy G := by
    refine ⟨hG, ?_⟩
    intro W V hW hV hw hs hc hn
    by_contra! h
    apply hn
    refine hm W V hW hV hw hs hc ?_
    intro f hf
    obtain ⟨F, hF, he⟩ := h f hf
    exact ⟨F, hF, he.symm⟩
  let e := (finBasis ℂ E).equivFunL
  have hopen := e.toHomeomorph.isOpenMap G hG
  apply isPseudoconvex_iff_complex.mpr
  apply (Complex.isPseudoconvex_image_continuousLinearEquiv e).mp
  exact ((Complex.isPseudoconvex_tfae hopen).out 5 1).mp
    ((Complex.isDomainOfHolomorphy_image_continuousLinearEquiv e).mpr hd)

end OTConverse
