module

public import OTConverse.Basic.Implications
public import KahlerExtension.Envelope.CousinDivision
public import KahlerExtension.Envelope.Riemann

/-!
# The universal property of a schlicht envelope

The criterion used in Theorems 1.3–1.5 implies the universal property
among connected Riemann domains. Simultaneous extension to an open subset
of the original vector space is a special case. Both conclusions follow
from holomorphic division on the pseudoconvex domain.
-/

public section

noncomputable section

open Set Filter Topology KahlerExtension

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {D G U : Set E}

/-- The envelope itself, with the inclusion as projection, is a Riemann
domain to which all holomorphic functions extend. -/
theorem IsEnvelope.isExtension (h : IsEnvelope D G) :
    IsConnected G ∧ IsLocalHomeomorph (Subtype.val : G → E) ∧
      ∃ i : D → G, Continuous i ∧ (∀ z : D, (i z : E) = z) ∧
        ∀ f : E → ℂ, DifferentiableOn ℂ f D →
          ∃ F : G → ℂ, HolomorphicOver (Subtype.val : G → E) F ∧ ∀ z : D, F (i z) = f z := by
  have hG := h.pseudoconvex.isOpen
  refine ⟨h.isConnected, hG.isOpenEmbedding_subtypeVal.isLocalHomeomorph,
    fun z => ⟨z, h.subset z.property⟩, continuous_subtypeVal.subtype_mk _, fun _ => rfl, ?_⟩
  intro f hf
  obtain ⟨F, hF, he⟩ := h.extendsHolomorphic f hf
  exact ⟨fun y => F y, fun y => ⟨G, F, hG, y.property, hF, EventuallyEq.rfl⟩,
    fun z => he z.property⟩

variable [FiniteDimensional ℂ E]

/-- Every Riemann domain to which all holomorphic functions on the domain
extend admits a unique map to the envelope over the ambient space. It is
a local homeomorphism and identifies the extensions. -/
theorem IsEnvelope.existsUnique_map (h : IsEnvelope D G) (hD : IsOpen D) (hne : D.Nonempty)
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {π : X → E} {ι : D → X}
    (hπ : IsLocalHomeomorph π) (hi : Continuous ι) (hs : ∀ z : D, π (ι z) = (z : E))
    (he : ∀ f : E → ℂ, DifferentiableOn ℂ f D →
      ∃ F : X → ℂ, HolomorphicOver π F ∧ ∀ z : D, F (ι z) = f z) :
    ∃! P : X → G, IsLocalHomeomorph P ∧ (∀ x, (P x : E) = π x) ∧
      (∀ z : D, (P (ι z) : E) = z) ∧
      ∀ f : E → ℂ, DifferentiableOn ℂ f G → ∀ F : X → ℂ, HolomorphicOver π F →
        (∀ z : D, F (ι z) = f z) → ∀ x, F x = f (P x) := by
  have hG := h.pseudoconvex.isOpen
  have hr := range_subset_of_hasDivisionAt hπ hi hs hD hne h.subset
    (fun f hf => he f (hf.mono h.subset)) (fun _ hy => h.pseudoconvex.hasDivisionAt hy)
  let P : X → G := fun x => ⟨π x, hr (mem_range_self x)⟩
  have hP : IsLocalHomeomorph P :=
    IsLocalHomeomorph.of_comp (g := Subtype.val) (f := P) hπ
      hG.isOpenEmbedding_subtypeVal.isLocalHomeomorph (hπ.continuous.subtype_mk _)
  refine ⟨P, ⟨hP, fun _ => rfl, hs, ?_⟩, fun Q hQ => funext fun x => Subtype.ext (hQ.2.1 x)⟩
  intro f hf F hF heq x
  have hg : HolomorphicOver π (f ∘ π) :=
    fun y => ⟨G, f, hG, (P y).property, hf, EventuallyEq.rfl⟩
  have hcomp : π ∘ ι = (Subtype.val : D → E) := funext hs
  have hiOpen := hπ.isOpenEmbedding_of_comp (f := ι)
    (hcomp ▸ hD.isOpenEmbedding_subtypeVal) hi
  have hne' : (range ι).Nonempty := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨_, mem_range_self (f := ι) ⟨z, hz⟩⟩
  have hFG : F = f ∘ π := by
    apply hF.eq_of_open hπ hg hiOpen.isOpen_range hne'
    rintro _ ⟨z, rfl⟩
    exact (heq z).trans (congrArg f (hs z).symm)
  exact congrFun hFG x

/-- Every pseudoconvex open set containing the domain contains its envelope. -/
theorem IsEnvelope.subset_of_pseudoconvex (h : IsEnvelope D G) (hD : IsOpen D)
    (hne : D.Nonempty) (hU : IsPseudoconvex U) (hs : D ⊆ U) : G ⊆ U :=
  h.extendsHolomorphic.subset_of_hasDivisionAt hD hne hs h.subset
    h.pseudoconvex.isOpen h.isConnected.isPreconnected (fun _ hy => hU.hasDivisionAt hy)

/-- Uniqueness of a schlicht envelope. -/
theorem IsEnvelope.unique (h : IsEnvelope D G) (h' : IsEnvelope D U)
    (hD : IsOpen D) (hne : D.Nonempty) : G = U :=
  Subset.antisymm (h.subset_of_pseudoconvex hD hne h'.pseudoconvex h'.subset)
    (h'.subset_of_pseudoconvex hD hne h.pseudoconvex h.subset)

end OTConverse
