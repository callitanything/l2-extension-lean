module

public import KahlerExtension.Extension.PrescribedSection.AnchorPolar
public import KahlerExtension.Foundations.AffineSection.NearAnchor
public import KahlerExtension.Foundations.Pluripolar.PolarCover

/-!
# Polarity at all reached points of a section

The interior-centered result of Lemma 3.3 applies in a ball
around each point reached on the section. Translate the pole
functions and pass to a countable subcover.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A : E → E →L[ℂ] E}
  {D G : Set E} [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [ν.IsAddHaarMeasure]

/-- Lemma 3.3 on one prescribed affine section. Let the extension of the form by zero be closed on
`G`, with `A` continuous and nonnegative on the open set `D` and with smooth cutoffs. If for every
radius some orthonormal pair of vectors of the section has the capacity test
`DetectsNonpolarCompacts` at the origin, then the points of the section of `G` outside `D` that
lie in the closure of the section of `D` form a pluripolar set. -/
theorem IsClosedZeroExtension.polar_section (h : IsClosedZeroExtension μ D G A)
    (hD : IsOpen D) (hA : ContinuousOn A D) (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v)
    (hcut : HasSmoothCutoffs D A)
    (ν : Measure S) [ν.IsAddHaarMeasure] (a : E) (L : S →ₗᵢ[ℂ] E)
    (hdet : ∀ t : ℝ, 0 < t → ∃ a b : S, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a, b⟫_ℂ = 0 ∧
      DetectsNonpolarCompacts ν a b 0 t) :
    IsPluripolar (((sectionMap a L ⁻¹' G) ∩ closure (sectionMap a L ⁻¹' D)) \
      (sectionMap a L ⁻¹' D)) := by
  apply isPluripolar_of_open_cover
  intro s hs
  obtain ⟨V₁, hV₁, hs₁, hi₁⟩ := h.1 (sectionMap a L s) hs.1.1
  obtain ⟨V₂, hV₂, hs₂, hc₂⟩ := h.2 (sectionMap a L s) hs.1.1
  let U := V₁ ∩ V₂
  have hU : IsOpen U := hV₁.inter hV₂
  have hsU : sectionMap a L s ∈ U := ⟨hs₁, hs₂⟩
  have hi (v w : E) : IntegrableOn (fun z => realTwoForm (A z) v w) (U ∩ D) μ :=
    (hi₁ v w).mono_set (inter_subset_inter_left D inter_subset_left)
  have hc : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      ∀ v w t, exteriorTest μ D A f v w t = 0 := by
    intro f hf hfc hfs
    exact hc₂ f hf hfc (hfs.trans inter_subset_right)
  obtain ⟨y, R, r, hr, hrR, hR1, hsy, hyU, hyD⟩ := near_anchor hU hD a L hsU hs.1.2
  have hR : 0 < R := hr.trans_le hrR
  have hpolar := anchor_polar hi hc hU hD hA hp hr hrR hyU hyD ν L hcut hR1 hdet
  refine ⟨ball y (R / 8), isOpen_ball, hsy, ?_⟩
  apply (hpolar.translate_preimage y).mono
  intro z hz
  refine ⟨?_, ?_⟩
  · have hdist : dist (z - y) (0 : S) < R / 8 := by
      simpa [dist_eq_norm] using hz.1
    exact ball_subset_closedBall hdist
  · intro hzD
    apply hz.2.2
    have heq : sectionMap (sectionMap a L y) L (z - y) = sectionMap a L z := by
      simp [sectionMap, map_sub]
    simpa only [mem_preimage, heq] using hzD

end KahlerExtension
