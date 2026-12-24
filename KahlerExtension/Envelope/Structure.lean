module

public import KahlerExtension.Contact.AmbientPseudoconvex
public import KahlerExtension.Cutoffs.KahlerDomain
public import KahlerExtension.Cutoffs.PolarDefect.Polar
public import KahlerExtension.Ambient.Geometry

/-!
# The ambient domain of a bounded complete Kähler domain

Theorem 1.2 without the potentials of part (b). The ambient domain is
the union of Definition 5.1. It is pseudoconvex, its defect is
pluripolar, the zero extension of the form is closed there and all
plurisubharmonic functions extend.
-/

public section

noncomputable section

open Set MeasureTheory Metric Module Topology
open scoped ContDiff

namespace KahlerExtension

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] {D : Set E} {A : E → E →L[ℂ] E}

/-- Theorem 1.2, parts (a), (c) and the first half of (b), for the union of
Definition 5.1. Dimension one is allowed. No vendored result is used. -/
theorem IsBoundedCompleteKahlerDomain.ambientRegion_basic [Nontrivial E]
    (h : IsBoundedCompleteKahlerDomain D A) :
    let G := ambientRegion (complexVolume E) D A
    IsPseudoconvex G ∧ IsConnected G ∧ D ⊆ G ∧ G ⊆ interior (closure D) ∧
      IsPluripolar (G \ D) ∧ IsClosedZeroExtension (complexVolume E) D G A ∧
      ExtendsPSH D G := by
  have hA1 := h.contDiffOn_one
  have hform : IsClosedZeroExtension (complexVolume E) D D A :=
    h.isClassicallyClosed.isClosedZeroExtension (μ := complexVolume E) h.isOpen hA1
  have hgeo := IsClosedZeroExtension.ambientRegion_geometry hform h.isOpen h.isConnected h.isBounded
  have hcl : IsClosedZeroExtension (complexVolume E) D
      (ambientRegion (complexVolume E) D A) A :=
    isClosedZeroExtension_ambientRegion (complexVolume E) D A
  refine ⟨h.isClassicallyClosed.isPseudoconvex_ambientRegion h.contDiffOn h.pos h.complete
      h.isBounded,
    hgeo.2.1, hgeo.2.2.2.1, hgeo.2.2.2.2.1, ?_, hcl,
    (h.isClassicallyClosed.extendsPSH_ambientRegion hA1 h.pos h.complete).2⟩
  exact IsClosedZeroExtension.isPluripolar_sdiff hcl h.isOpen
    (hgeo.2.2.2.2.1.trans interior_subset) h.contDiffOn h.formValue_nonneg
    (h.complete.hasSmoothCutoffs hA1.continuousOn h.pos)

end KahlerExtension
