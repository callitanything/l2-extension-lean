module

public import KahlerExtension.Foundations.Plurisubharmonic.PSH
public import KahlerExtension.Foundations.AffineSection.Affine
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Pseudoconvex open sets and affine sections

Use the continuous plurisubharmonic exhaustion definition in Lemma 2.3.
Connectedness is distinct from pseudoconvexity. Even a nonempty affine
slice of a connected open set can have several components.
-/

@[expose] public section

noncomputable section

open Set Topology Metric

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set E}

/-- Continuous real-valued plurisubharmonic exhaustion. -/
def IsPseudoconvex (D : Set E) : Prop :=
  IsOpen D ∧ ∃ u : E → ℝ, ContinuousOn u D ∧ IsPSHOn (fun z => (u z : EReal)) D ∧
    ∀ c : ℝ, IsCompact {z ∈ D | u z ≤ c}

/-- The empty set is pseudoconvex. -/
theorem isPseudoconvex_empty : IsPseudoconvex (∅ : Set E) := by
  refine ⟨isOpen_empty, fun _ => 0, continuousOn_const, ?_, ?_⟩
  · simpa using isPSHOn_const (0 : EReal) (by simp) (∅ : Set E)
  · intro c
    simp

/-- A pseudoconvex set is open by definition. -/
theorem IsPseudoconvex.isOpen (h : IsPseudoconvex D) : IsOpen D := by
  exact h.1

section Affine

variable {F S : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  {U : Set F}

/-- The preimage of a pseudoconvex set under the isometric affine parametrization `z ↦ a + L z` of
a finite-dimensional complex affine subspace is pseudoconvex. -/
theorem IsPseudoconvex.section (h : IsPseudoconvex U) (a : F) (L : S →ₗᵢ[ℂ] F) :
    IsPseudoconvex (sectionMap a L ⁻¹' U) := by
  obtain ⟨hU, u, hu, hpsh, hcompact⟩ := h
  have hm := (sectionMap_isometry a L).continuous
  refine ⟨hU.preimage hm, u ∘ sectionMap a L, ?_, ?_, ?_⟩
  · exact hu.comp hm.continuousOn (fun _ hz => hz)
  · change IsPSHOn (fun z => (u (a + L z) : EReal)) {z | a + L z ∈ U}
    exact hpsh.affine a L.toContinuousLinearMap
  · intro c
    have hc : IsCompact (U ∩ {z | u z ≤ c}) := hcompact c
    change IsCompact ((sectionMap a L ⁻¹' U) ∩ {z | (u ∘ sectionMap a L) z ≤ c})
    exact compact_sublevel_section hc a L

omit [FiniteDimensional ℂ S] in
/-- The preimage of a bounded set under the isometric affine parametrization `z ↦ a + L z` is
bounded, and its diameter is at most that of the set. -/
theorem section_bounded_diam (h : Bornology.IsBounded U) (a : F) (L : S →ₗᵢ[ℂ] F) :
    Bornology.IsBounded (sectionMap a L ⁻¹' U) ∧ diam (sectionMap a L ⁻¹' U) ≤ diam U := by
  have hi := sectionMap_isometry a L
  have hb : Bornology.IsBounded (sectionMap a L ⁻¹' U) := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp h
    apply Metric.isBounded_iff.mpr
    refine ⟨C, ?_⟩
    intro x hx y hy
    rw [← hi.dist_eq x y]
    exact hC hx hy
  refine ⟨hb, ?_⟩
  rw [← hi.diam_image]
  exact Metric.diam_mono (Set.image_preimage_subset _ _) h

end Affine

end KahlerExtension
