module

public import KahlerExtension.Extension.PrescribedSection.AnchorNull
public import KahlerExtension.Extension.PrescribedSection.MixedAnchor
public import KahlerExtension.Extension.PrescribedSection.PolarCore

/-!
# Polarity of the inner defect on an anchored section

Lemma 3.3 on a plane only needs the detection part of Lemma 2.2.
Use nullity and the uniform mixed bound on the same core.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {x : E} {A : E → E →L[ℂ] E}
  {D U : Set E} {r R : ℝ} [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [ν.IsAddHaarMeasure]

/-- Under the hypotheses of `anchor_null` with R ≤ 1, the part of the closed ball of radius R / 8
outside `D` is pluripolar in the section. The hypothesis on the section is that for every radius
some orthonormal pair of its vectors has the capacity test `DetectsNonpolarCompacts` at the
origin. -/
theorem anchor_polar
    (hi : ∀ a b : E, IntegrableOn (fun z => realTwoForm (A z) a b) (U ∩ D) μ)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      ∀ a b c, exteriorTest μ D A f a b c = 0)
    (hU : IsOpen U) (hD : IsOpen D) (hA : ContinuousOn A D)
    (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v)
    (hr : 0 < r) (hrR : r ≤ R)
    (hx : closedBall x (6 * R) ⊆ U) (hxD : closedBall x (3 * r) ⊆ D)
    (ν : Measure S) [ν.IsAddHaarMeasure] (L : S →ₗᵢ[ℂ] E)
    (hcut : HasSmoothCutoffs D A) (hR1 : R ≤ 1)
    (hdet : ∀ t : ℝ, 0 < t → ∃ a b : S, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a, b⟫_ℂ = 0 ∧
      DetectsNonpolarCompacts ν a b 0 t) :
    IsPluripolar (closedBall (0 : S) (R / 8) \ (sectionMap x L ⁻¹' D)) := by
  have hR : 0 < R := hr.trans_le hrR
  obtain ⟨a, b, ha, hb, hab, hdetect⟩ := hdet (2 * R) (by positivity)
  have hnull := anchor_null hi h hU hD hA hp hr hrR hx hxD ν L hcut
  have hnull' : ν (closedBall (0 : S) (R / 2) \ (sectionMap x L ⁻¹' D)) = 0 := by
    apply measure_mono_null _ hnull
    exact sdiff_subset_sdiff_left (closedBall_subset_ball (by linarith : R / 2 < R))
  have hopen : IsOpen (sectionMap x L ⁻¹' D) :=
    hD.preimage (sectionMap_isometry x L).continuous
  have hpos : ∀ z ∈ sectionMap x L ⁻¹' D, ∀ v, 0 ≤ formValue (sectionForm x L A z) v := by
    intro z hz v
    rw [sectionForm_apply]
    exact hp _ hz _
  have hmass := anchor_mixed_mass hi h hU hD hA hp hr hrR hx hxD ν L ha hb hab hR le_rfl
  exact polar_core_of_mixed_mass hopen hpos (hcut.section x L) hR hR1 hnull' hmass ha hb hab hdetect

end KahlerExtension
