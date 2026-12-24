module

public import KahlerExtension.Ambient.Region
public import KahlerExtension.Foundations.ExtensionEstimate

/-!
# The geometry of the ambient union

Lemma 5.2(a) and the set identities in (b). The condition on the
initial form is used to place D in the union.
-/

public section

noncomputable section

open Set MeasureTheory Topology Metric

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  {μ : Measure E} {D : Set E} {A : E → E →L[ℂ] E}

/-- Lemma 5.2(a). Let `D` be a bounded connected open set on which the form is closed in the sense
of distributions. Then the ambient region `G` is open, connected and bounded, satisfies
`D ⊆ G ⊆ interior (closure D)`, and has the same closure and the same diameter as `D`. -/
theorem IsClosedZeroExtension.ambientRegion_geometry (h : IsClosedZeroExtension μ D D A)
    (hD : IsOpen D) (hc : IsConnected D) (hb : Bornology.IsBounded D) :
    let G := ambientRegion μ D A
    IsOpen G ∧ IsConnected G ∧ Bornology.IsBounded G ∧
    D ⊆ G ∧ G ⊆ interior (closure D) ∧ closure G = closure D ∧ diam G = diam D := by
  have hDG : D ⊆ ambientRegion μ D A := (h.isAmbientPatch_self hD).subset
  have hGI : ambientRegion μ D A ⊆ interior (closure D) := ambientRegion_subset μ D A
  have hGC : ambientRegion μ D A ⊆ closure D := hGI.trans interior_subset
  obtain ⟨hbounded, hdiam⟩ := bounded_diam_of_sandwich hb hDG hGC
  exact ⟨isOpen_ambientRegion μ D A, hc.subset_closure hDG hGC, hbounded, hDG, hGI,
    closure_eq_of_sandwich hDG hGC, hdiam⟩

/-- The set identities in Lemma 5.2(b). Put `U = interior (closure D)`, `S = U \ G` and
`H = U \ D`, where `G` is the ambient region of an open set `D` with closed form. Then `S` is
relatively closed in `U`, `S ⊆ H`, and `G \ D = H ∩ G = H \ S`. -/
theorem IsClosedZeroExtension.ambientRegion_sdiff (h : IsClosedZeroExtension μ D D A)
    (hD : IsOpen D) :
    let G := ambientRegion μ D A
    let U := interior (closure D)
    let S := U \ G
    let H := U \ D
    IsClosed ((Subtype.val : U → E) ⁻¹' S) ∧ S ⊆ H ∧ G \ D = H ∩ G ∧ G \ D = H \ S := by
  have hDG : D ⊆ ambientRegion μ D A := (h.isAmbientPatch_self hD).subset
  have hGU : ambientRegion μ D A ⊆ interior (closure D) := ambientRegion_subset μ D A
  have hclosed : IsClosed ((Subtype.val : interior (closure D) → E) ⁻¹'
      (interior (closure D) \ ambientRegion μ D A)) := by
    have heq : (Subtype.val : interior (closure D) → E) ⁻¹'
        (interior (closure D) \ ambientRegion μ D A) =
        ((Subtype.val : interior (closure D) → E) ⁻¹' ambientRegion μ D A)ᶜ := by
      ext x
      simp
    rw [heq]
    exact ((isOpen_ambientRegion μ D A).preimage continuous_subtypeVal).isClosed_compl
  refine ⟨hclosed, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨hx.1, fun hxD => hx.2 (hDG hxD)⟩
  · ext x
    simp only [mem_sdiff, mem_inter_iff]
    constructor
    · rintro ⟨hxG, hxD⟩
      exact ⟨⟨hGU hxG, hxD⟩, hxG⟩
    · rintro ⟨⟨hxU, hxD⟩, hxG⟩
      exact ⟨hxG, hxD⟩
  · ext x
    simp only [mem_sdiff]
    constructor
    · rintro ⟨hxG, hxD⟩
      exact ⟨⟨hGU hxG, hxD⟩, fun h => h.2 hxG⟩
    · rintro ⟨⟨hxU, hxD⟩, hxS⟩
      exact ⟨by by_contra hn; exact hxS ⟨hxU, hn⟩, hxD⟩

end KahlerExtension
