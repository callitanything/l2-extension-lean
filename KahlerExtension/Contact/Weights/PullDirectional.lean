module

public import KahlerExtension.Contact.Weights.PlaneDirectional
public import KahlerExtension.Contact.Weights.WindowPull
public import KahlerExtension.Foundations.AffineSection.PlaneOrth

/-!
# An ambient directional test on a plane

The directional estimate on a translate of a two-plane for functions given on the ambient space,
with constants independent of the translate. The bound contains the volume of the slice of the
support of the ambient cutoff, which is integrated over the translates in Lemma 6.3.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D N F : Set E} {g : E → ℝ} {c s K : ℝ} {U : Set E} {u : E → ℝ}
  {M : ℝ} {ξ : E → ℝ} {φ : ℝ → ℝ} {H : ℝ}

/-- The estimate of `HasPlaneMassTests.directional_bound` on the translate y + `P` of a complex
two-plane, for a unit vector a of `P`. The functions u, φ and g and the weight window are given on
the ambient space, and the mass tests on the translate. The volume in the bound is that of the
slice of the support of ξ. The other constants do not depend on the translate. -/
theorem section_directional_bound (P : Submodule ℂ E) (y : (Pᗮ : Submodule ℂ E))
    (hd : Module.finrank ℂ P = 2) (a : P) (ha : ‖a‖ = 1)
    (hU : IsOpen U) (hu : IsPSHOn (fun z => (u z : EReal)) U)
    (h0 : ∀ z ∈ U, 0 ≤ u z) (hD : D ⊆ U)
    (hF : IsCompact F) (hc : 0 < c) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hξ : IsWeightWindow U u F ξ M H)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (hgd : tsupport g ⊆ N ∩ D)
    (hφ : ContDiff ℝ 1 φ) (hdφ : ∀ x, |deriv φ x| ≤ 1) :
    let L := sectionMap y.val P.subtypeₗᵢ
    HasPlaneMassTests (L ⁻¹' D) (L ⁻¹' N) (L ⁻¹' F) c s K →
    |∫ z : P, φ (u (L z)) * fderiv ℝ g (L z) (a : E) ∂complexVolume ↥P| ≤
      (s * K / c) * (4 * (M ^ 2 * H)) * (complexVolume ↥P).real (L ⁻¹' tsupport ξ) + 2 +
        ∫ z : P, g (L z) ^ 2 ∂complexVolume ↥P := by
  intro L ht
  let : CompleteSpace P := FiniteDimensional.completeSpace ℂ P
  let L' : P →L[ℝ] E := P.subtypeₗᵢ.toContinuousLinearMap.restrictScalars ℝ
  have hLd : ContDiff ℝ 1 L := by
    change ContDiff ℝ 1 (fun z : P => y.val + (z : E))
    exact contDiff_const.add L'.contDiff
  have hLc : Continuous L := hLd.continuous
  have hg' : ContDiff ℝ 1 (g ∘ L) := hg.comp hLd
  have hsub : tsupport (g ∘ L) ⊆ L ⁻¹' tsupport g :=
    tsupport_section_subset y.val P.subtypeₗᵢ g
  have hgc' : HasCompactSupport (g ∘ L) :=
    (compact_section_preimage y.val P.subtypeₗᵢ hgc).of_isClosed_subset
      (isClosed_tsupport _) hsub
  have hgd' : tsupport (g ∘ L) ⊆ L ⁻¹' N ∩ L ⁻¹' D := by
    exact hsub.trans (preimage_mono hgd)
  obtain ⟨b, hb, hab⟩ := exists_orthogonal_unit hd a
  have hu' : IsPSHOn (fun z : P => (u (L z) : EReal)) (L ⁻¹' U) := by
    change IsPSHOn (fun z : P => (u (y.val + (z : E)) : EReal))
      {z : P | y.val + (z : E) ∈ U}
    exact hu.affine y.val P.subtypeₗᵢ.toContinuousLinearMap
  have htest := ht.directional_bound (compact_section_preimage y.val P.subtypeₗᵢ hF)
    hc hs hK (hξ.section (P := P) y.val) (hU.preimage hLc) hu'
    (fun z hz => h0 (L z) hz) (preimage_mono hD) ha hb hab hg' hgc' hgd' hφ hdφ
  have hderiv (z : P) : fderiv ℝ (g ∘ L) z a = fderiv ℝ g (L z) (a : E) := by
    have hmap : HasFDerivAt L L' z := by
      change HasFDerivAt (fun z : P => y.val + (z : E)) L' z
      exact L'.hasFDerivAt.const_add y.val
    have he := ((hg.differentiable (by norm_num) (L z)).hasFDerivAt.comp z hmap).fderiv
    rw [he]
    rfl
  have hξsub : tsupport (ξ ∘ L) ⊆ L ⁻¹' tsupport ξ :=
    tsupport_section_subset y.val P.subtypeₗᵢ ξ
  have hcompact : IsCompact (L ⁻¹' tsupport ξ) :=
    compact_section_preimage y.val P.subtypeₗᵢ hξ.2.1
  have hmeasure : (complexVolume P).real (tsupport (ξ ∘ L)) ≤
      (complexVolume P).real (L ⁻¹' tsupport ξ) :=
    measureReal_mono hξsub hcompact.measure_lt_top.ne
  have hcoef : 0 ≤ (s * K / c) * (4 * (M ^ 2 * H)) := by
    have hH : 0 ≤ H := hξ.2.2.2.2.2.2.2.1
    positivity
  have hbound := mul_le_mul_of_nonneg_left hmeasure hcoef
  have hh : |∫ z : P, φ (u (L z)) * fderiv ℝ g (L z) (a : E) ∂complexVolume P| ≤
      (s * K / c) * (4 * (M ^ 2 * H * (complexVolume P).real (tsupport (ξ ∘ L)))) + 2 +
        ∫ z : P, g (L z) ^ 2 ∂complexVolume P := by
    simpa only [Function.comp_apply, hderiv] using htest
  nlinarith

end KahlerExtension
