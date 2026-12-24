module

public import KahlerExtension.Cutoffs.Smooth.RadiusChoice
public import KahlerExtension.Cutoffs.Smooth.AverageRay
public import KahlerExtension.Cutoffs.Smooth.Support
public import KahlerExtension.Cutoffs.Smooth.Translation
public import KahlerExtension.Foundations.AffineSection.Volume

/-!
# One smooth cutoff at a prescribed radius

Lemma 3.1(a), before converting the real derivative bound to the
complex form inequality. The derivative estimate holds at every point
of the open set, including the boundary of the support.
-/

public section

noncomputable section

open Set Topology Metric Filter MeasureTheory
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {D : Set E} {A : E → E →L[ℂ] E} {ρ : E → ℝ}
  [MeasurableSpace E] [BorelSpace E]

/-- Let the form be continuous and positive definite on the open set D, and let ρ have the
segment bound for it and compact sublevels in D. For every R > 0 there is a smooth χ with values
in [0, 1] and compact support in D that equals one where ρ ≤ R / 2 and satisfies |dχ(v)| ≤ √(8
`formValue (A x) v`) / R on D. -/
theorem HasSegmentBound.smooth_cutoff (hs : HasSegmentBound D (formValue ∘ A) ρ)
    (hD : IsOpen D) (hA : ContinuousOn A D)
    (hp : ∀ z ∈ D, ∀ v : E, v ≠ 0 → 0 < formValue (A z) v)
    (hc : ∀ s, 0 < s → IsCompact (D ∩ {z | ρ z ≤ s}))
    {R : ℝ} (hR : 0 < R) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D ∧
      (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧ (∀ y ∈ D, ρ y ≤ R / 2 → χ y = 1) ∧
      ∀ x ∈ D, ∀ v, |fderiv ℝ χ x v| ≤ Real.sqrt (8 * formValue (A x) v) / R := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hlip := hs.locallyLipschitzOn hD hA
  have hρ : ContinuousOn ρ D := hlip.continuousOn
  obtain ⟨r, hr, hplateau, hmetric⟩ := exists_smoothing_radius hD hR hρ hc hA hp
  obtain ⟨k, hk, hkc, hkn, hki, hks⟩ := exists_smooth_kernel (complexVolume E) hr
  let f := plateau D ρ R
  let χ := smoothAverage (complexVolume E) k f
  have hK : IsCompact (D ∩ {z | ρ z ≤ 2 * R}) := hc _ (by positivity)
  have hf : Continuous f := continuous_plateau hD hlip hR hK
  have hfs : tsupport f ⊆ D ∩ {z | ρ z ≤ 2 * R} := tsupport_plateau_subset hR hK
  have hχ : ContDiff ℝ ∞ χ := smoothAverage_contDiff hk hkc hf
  have hχc : HasCompactSupport χ := compact_smoothAverage hks hr hfs hK
  have hχD : tsupport χ ⊆ D := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := tsupport_smoothAverage_near hks hr hfs hx
    exact (hmetric p hp x hxp).1 (mem_ball_self (by positivity))
  refine ⟨χ, hχ, hχc, hχD, ?_, ?_, ?_⟩
  · intro y
    exact smoothAverage_mem hk.continuous hkc hkn hki hf (plateau_mem D ρ R) y
  · intro y hy hyle
    apply smoothAverage_eq_const hks hki
    intro z hz
    have hz' := hplateau y ⟨hy, hyle⟩ hz
    exact plateau_eq_one hR hz'.1 hz'.2
  · intro x hx v
    by_cases hxs : x ∈ tsupport χ
    · obtain ⟨p, hp, hxp⟩ := tsupport_smoothAverage_near hks hr hfs hxs
      obtain ⟨hxball, hq⟩ := hmetric p hp x hxp
      exact smoothAverage_fderiv_le hk hkc hkn hki hks hf (hs.plateau_increment hR hr hxball hq v)
    · rw [fderiv_of_notMem_tsupport ℝ hxs]
      simpa using div_nonneg (Real.sqrt_nonneg (8 * formValue (A x) v)) hR.le

end KahlerExtension
