module

public import KahlerExtension.Contact.PlaneEstimates.Polar
public import KahlerExtension.Contact.PlaneEstimates.PullContact
public import KahlerExtension.Foundations.AffineSection.PlaneBall
public import KahlerExtension.Contact.PlaneEstimates.Localize

/-!
# Pluripolarity of the missing positive levels

For a fixed contact ball the conclusion of (5.1), hence (6.3),
follows from polarity on almost every slice and the strict
smooth localization tests on the translated planes. An empty
open section needs no geometric assertions about its boundary.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D G U : Set E} {q : E → ℝ} {p : E} {r : ℝ}

/-- Let a contact ball for `G` inside `U` be given. Suppose that for every complex two-plane `P`
the set `G \ D` is pluripolar on almost every translate of `P`, and that the localization property
`HasBallLocalization` holds on every translate. Then the part of the ball outside `D` where q > 0
is pluripolar on almost every translate of each two-plane on which q has a positive Levi bound. -/
theorem IsContactBall.polar_sections_of_ae (h : IsContactBall U G p r q)
    (hD : IsOpen D)
    (hg : ∀ P : Submodule ℂ E, Module.finrank ℂ P = 2 →
      ∀ᵐ y ∂complexVolume ↥(Pᗮ), IsPluripolar (sectionMap y.val P.subtypeₗᵢ ⁻¹' (G \ D)))
    (hloc : ∀ P : Submodule ℂ E, Module.finrank ℂ P = 2 →
      ∀ y : (Pᗮ : Submodule ℂ E),
        let L := sectionMap y.val P.subtypeₗᵢ
        HasBallLocalization (L ⁻¹' D) (L ⁻¹' U)) :
    HasPolarContactSections D p r q := by
  intro P hP hlev
  obtain ⟨c, hc, hbound⟩ := hlev
  filter_upwards [hg P hP] with y hy
  let L := sectionMap y.val P.subtypeₗᵢ
  change IsPluripolar {z : P | L z ∈ ball p r ∧ L z ∉ D ∧ 0 < q (L z)}
  by_cases hne : (L ⁻¹' ball p r).Nonempty
  · obtain ⟨x, ρ, hρ, hball, hclosed, hsphere⟩ := section_ball P y.val p hne
    obtain ⟨hU, hq, hpositive, hboundary⟩ := h.pull_contact P y.val hbound hclosed hsphere
    have hpole : IsPluripolar {z | z ∈ sphere x ρ ∧ z ∉ L ⁻¹' D ∧ 0 ≤ (q ∘ L) z} :=
      hy.mono hboundary
    have hout := (hloc P hP y).polar_boundary (hD.preimage (sectionMap_isometry _ _).continuous)
      hU hρ hq hc hpositive hpole
    convert hout using 1
    ext z
    simp only [mem_ofPred_eq, Function.comp_apply, mem_preimage]
    have hh : L z ∈ ball p r ↔ z ∈ ball x ρ := by
      change z ∈ L ⁻¹' ball p r ↔ _
      rw [hball]
    exact and_congr hh Iff.rfl
  · have hempty : {z : P | L z ∈ ball p r ∧ L z ∉ D ∧ 0 < q (L z)} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hne ⟨z, hz.1⟩
    rw [hempty]
    exact isPluripolar_empty

end KahlerExtension
