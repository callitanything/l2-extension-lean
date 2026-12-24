module

public import KahlerExtension.Foundations.Current.SmoothExchange
public import KahlerExtension.Foundations.Current.ClassicalForm

/-!
# Closedness of a smoothed form

The convolution of a form with an averaging kernel is classically closed if the extension of the
form by zero passes the closedness tests. The reflected kernel is the test function, as in
Lemma 7.1. The result is used for Theorem 1.2(b).
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {D U N : Set E}
  {A : E → E →L[ℂ] E} {k : E → ℝ} {r : ℝ}

/-- Let the coefficients of `A` be integrable on `U` ∩ `D`, and let the extension by zero satisfy
all closedness tests on `U`. Let `B` be a field whose real two-form coefficients are the
convolutions of those of `A`, extended by zero outside `U` ∩ `D`, with an averaging kernel of radius
`r`. Then `B` is closed on every set `N` whose points have closed `r`-balls contained in `U`. -/
theorem isClassicallyClosed_of_slide
    (hi : ∀ a b : E, IntegrableOn (fun z => realTwoForm (A z) a b) (U ∩ D) μ)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      ∀ a b c, exteriorTest μ D A f a b c = 0)
    (hU : IsOpen U) (hD : IsOpen D) (hk : IsAverageKernel μ r k)
    (hN : ∀ x ∈ N, closedBall x r ⊆ U) {B : E → E →L[ℂ] E}
    (hB : ∀ x a b, realTwoForm (B x) a b =
      slide μ ((U ∩ D).indicator (fun z => realTwoForm (A z) a b)) k x) :
    IsClassicallyClosed N B := by
  intro x hx a b c
  obtain ⟨hr, hkC, hkc, hks, hkn, hkI, hkrot⟩ := hk
  let g : E → ℝ := fun z => k (x - z)
  have hg : ContDiff ℝ ∞ g := hkC.comp (contDiff_const.sub contDiff_id)
  have hgc : HasCompactSupport g := hkc.comp_homeomorph (Homeomorph.subLeft x)
  have hgs : tsupport g ⊆ U := by
    apply Subset.trans _ (hN x hx)
    have hsub : tsupport g ⊆ (fun z : E => x - z) ⁻¹' tsupport k :=
      tsupport_comp_subset_preimage k (continuous_const.sub continuous_id)
    intro z hz
    have hz' := hks (hsub hz)
    simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hz'
  have hder (z v : E) : fderiv ℝ g z v = -fderiv ℝ k (x - z) v := by
    dsimp [g]
    change fderiv ℝ (k ∘ (fun z : E => x - z)) z v = _
    rw [fderiv_comp z ((hkC.differentiable (by simp)) (x - z))
      ((differentiableAt_const x).sub differentiableAt_id)]
    change (fderiv ℝ k (x - z)) ((fderiv ℝ (fun z : E => (fun _ : E => x) z - (fun z : E => z) z) z) v) = _
    have hd : HasFDerivAt (fun z : E => x - z) (-ContinuousLinearMap.id ℝ E) z := by
      have hh := (hasFDerivAt_const (𝕜 := ℝ) x z).sub (hasFDerivAt_id z)
      have heq : (fun y : E => x - y) = (fun _ : E => x) - id := by
        ext y
        rfl
      rw [heq]
      simpa only [zero_sub] using hh
    rw [hd.fderiv]
    simp
  have hloc (v w : E) : LocallyIntegrable ((U ∩ D).indicator (fun z => realTwoForm (A z) v w)) μ :=
    ((hi v w).integrable_indicator (hU.inter hD).measurableSet).locallyIntegrable
  have hterm (v w t : E) : IntegrableOn
      (fun z => fderiv ℝ g z v * realTwoForm (A z) w t) D μ := by
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
    have hcont : Continuous (fun z => fderiv ℝ g z v) :=
      (hg1.continuous_fderiv (by norm_num)).clm_apply continuous_const
    obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support (hgc.fderiv_apply ℝ v)
    have hiK : IntegrableOn (fun z => realTwoForm (A z) w t) (tsupport g ∩ D) μ :=
      (hi w t).mono_set (inter_subset_inter_left D hgs)
    have hp := hiK.bdd_mul hcont.aestronglyMeasurable (Filter.Eventually.of_forall hC)
    have hpK : IntegrableOn (fun z => fderiv ℝ g z v * realTwoForm (A z) w t)
        (tsupport g) (μ.restrict D) := by
      simpa only [IntegrableOn, Measure.restrict_restrict hgc.measurableSet] using hp
    apply hpK.integrable_of_forall_notMem_eq_zero
    intro z hz
    simp [fderiv_of_notMem_tsupport ℝ hz]
  have hex (v w t : E) :
      fderiv ℝ (fun z => realTwoForm (B z) w t) x v =
        -(∫ z in D, fderiv ℝ g z v * realTwoForm (A z) w t ∂μ) := by
    have hfun : (fun z => realTwoForm (B z) w t) =
        slide μ ((U ∩ D).indicator (fun z => realTwoForm (A z) w t)) k := by
      funext z
      exact hB z w t
    rw [hfun, slide_deriv (hloc w t) hkC hkc]
    unfold slide
    rw [← integral_neg, ← integral_indicator hD.measurableSet]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hzD : z ∈ D
    · by_cases hzU : z ∈ U
      · simp [hzD, hzU, hder, mul_comm]
      · have hzG : z ∉ tsupport g := fun hh => hzU (hgs hh)
        have hz0 := fderiv_of_notMem_tsupport ℝ hzG
        simp [hzD, hzU, hz0]
    · simp [hzD]
  rw [hex a b c, hex b c a, hex c a b]
  have hh := h g hg hgc hgs a b c
  unfold exteriorTest at hh
  have hadd := integral_add ((hterm a b c).add (hterm b c a)) (hterm c a b)
  simp only [Pi.add_apply] at hadd
  rw [hadd, integral_add (hterm a b c) (hterm b c a)] at hh
  linarith

end KahlerExtension
