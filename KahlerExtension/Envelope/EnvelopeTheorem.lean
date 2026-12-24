module

public import KahlerExtension.Envelope.CousinDivision
public import KahlerExtension.Ambient.Geometry
public import KahlerExtension.Contact.AmbientPseudoconvex
public import KahlerExtension.Cutoffs.KahlerDomain

/-!
# The ambient domain as an envelope

For Corollary 1.3. The domain of Definition 5.1 is a pseudoconvex domain to which all
holomorphic functions extend, in every dimension. Uniqueness and the comparison with
the domain of Theorem 1.2 are in `KahlerExtension.MainTheorems`.
-/

public section

noncomputable section

open Set MeasureTheory Metric Module Topology Filter
open scoped ContDiff

namespace KahlerExtension

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
/-- Every subset of a space of dimension zero is pseudoconvex. -/
theorem isPseudoconvex_of_subsingleton [Subsingleton E] (D : Set E) : IsPseudoconvex D := by
  refine ⟨isOpen_discrete D, fun _ => 0, continuousOn_const, ?_, fun c => ?_⟩
  · simpa using isPSHOn_const (0 : EReal) (by simp) D
  · exact (Set.toFinite _).isCompact

/-- Remark 6.5: a pseudoconvex set that contains D
contains every domain to which all holomorphic functions on D extend. -/
theorem ExtendsHolomorphic.subset_pseudoconvex {D G Ω : Set E} (hext : ExtendsHolomorphic D G)
    (hD : IsOpen D) (hne : D.Nonempty) (hDG : D ⊆ G) (hG : IsOpen G) (hc : IsConnected G)
    (hΩ : IsPseudoconvex Ω) (hDΩ : D ⊆ Ω) : G ⊆ Ω :=
  hext.subset_of_hasDivisionAt hD hne hDΩ hDG hG hc.isPreconnected fun _ hy => hΩ.hasDivisionAt hy

variable [MeasurableSpace E] [BorelSpace E] {D : Set E} {A : E → E →L[ℂ] E}

/-- The domain of Definition 5.1 has the properties in the existence part of Corollary 1.3, in
every dimension: it is a pseudoconvex domain that contains `D`, and every holomorphic function
on `D` extends to it. No vendored result is used. Uniqueness is
`IsBoundedCompleteKahlerDomain.existsUnique_envelope`. -/
theorem IsBoundedCompleteKahlerDomain.ambientRegion_envelope
    (h : IsBoundedCompleteKahlerDomain D A) :
    IsPseudoconvex (ambientRegion (complexVolume E) D A) ∧
      IsConnected (ambientRegion (complexVolume E) D A) ∧
      D ⊆ ambientRegion (complexVolume E) D A ∧
      ExtendsHolomorphic D (ambientRegion (complexVolume E) D A) := by
  have hA1 := h.contDiffOn_one
  have hgeom := (h.isClassicallyClosed.isClosedZeroExtension (μ := complexVolume E) h.isOpen
    hA1).ambientRegion_geometry h.isOpen h.isConnected h.isBounded
  refine ⟨?_, hgeom.2.1, hgeom.2.2.2.1,
    h.isClassicallyClosed.extendsHolomorphic_ambientRegion hA1 h.pos h.complete h.isBounded⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact isPseudoconvex_of_subsingleton _
  · exact h.isClassicallyClosed.isPseudoconvex_ambientRegion h.contDiffOn h.pos h.complete
      h.isBounded

end KahlerExtension
