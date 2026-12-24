module

public import KahlerExtension.Foundations.Current.WeakExchange
public import KahlerExtension.Foundations.Averages.KernelMass
public import KahlerExtension.Foundations.Averages.WeakSlide

/-!
# Exchange for smoothed diagonal coefficients

Apply the closedness tests to the reflected kernel in Lemma 7.1.
Only the coefficient on the given patch enters the smoothing.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {x : E} {k : E → ℝ}
  {A : E → E →L[ℂ] E} {D U : Set E} {r : ℝ} [FiniteDimensional ℂ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The diagonal coefficient on an open patch, extended by zero. -/
def localDiagonal (U D : Set E) (A : E → E →L[ℂ] E) (v : E) : E → ℝ :=
  (U ∩ D).indicator (fun z => formValue (A z) v)

omit [FiniteDimensional ℂ E] [μ.IsAddHaarMeasure] in
/-- If the real two-form coefficients of `A` are integrable on `U` ∩ `D`, then every diagonal
coefficient, extended by zero, is integrable on `E`. -/
theorem diagonal_integrable (hi : ∀ a b : E, IntegrableOn (fun z => realTwoForm (A z) a b) (U ∩ D) μ)
    (hU : IsOpen U) (hD : IsOpen D) (v : E) :
    Integrable (localDiagonal U D A v) μ := by
  have hform : IntegrableOn (fun z => formValue (A z) v) (U ∩ D) μ := by
    have heq : (fun z => formValue (A z) v) =
        (fun z => (1 / 2 : ℝ) * realTwoForm (A z) v (Complex.I • v)) := by
      funext z
      rw [realTwoForm_j]
      ring
    rw [heq]
    exact (hi v (Complex.I • v)).const_mul (1 / 2 : ℝ)
  exact hform.integrable_indicator (hU.inter hD).measurableSet

/-- Let the extension of the form by zero satisfy all closedness tests on `U`, and let the closed
ball of radius `r` about `x` lie in `U`. For the diagonal coefficients averaged with a kernel of
radius `r`, the Levi form at `x` in the direction `w` of the average for `v` equals the Levi form in
the direction `v` of the average for `w`. -/
theorem smooth_exchange (hi : ∀ a b : E, IntegrableOn (fun z => realTwoForm (A z) a b) (U ∩ D) μ)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
       ∀ a b c, exteriorTest μ D A f a b c = 0)
    (hU : IsOpen U) (hD : IsOpen D) (hk : IsAverageKernel μ r k)
    (hx : closedBall x r ⊆ U) (v w : E) :
    leviValue (slide μ (localDiagonal U D A v) k) x w =
      leviValue (slide μ (localDiagonal U D A w) k) x v := by
  obtain ⟨hr, hkC, hkc, hks, hkn, hkI, hkrot⟩ := hk
  let g : E → ℝ := fun z => k (x - z)
  have hg : ContDiff ℝ ∞ g := hkC.comp (contDiff_const.sub contDiff_id)
  have hgc : HasCompactSupport g := hkc.comp_homeomorph (Homeomorph.subLeft x)
  have hgs : tsupport g ⊆ U := by
    apply Subset.trans _ hx
    have hsub : tsupport g ⊆ (fun z : E => x - z) ⁻¹' tsupport k :=
      tsupport_comp_subset_preimage k (continuous_const.sub continuous_id)
    intro z hz
    have hz' := hks (hsub hz)
    simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hz'
  have he (z a : E) : leviValue g z a = leviValue k (x - z) a := by
    have ha := leviValue_affine x (-ContinuousLinearMap.id ℂ E) z a
      (show ContDiffAt ℝ 2 k (x + (-ContinuousLinearMap.id ℂ E) z) by
        exact (hkC.of_le (by simp)).contDiffAt)
    have hn : leviValue k (x - z) (-a) = leviValue k (x - z) a := by
      have hh := leviValue_smul k (x - z) a (-1 : ℂ)
      simpa using hh
    have ha' : leviValue g z a = leviValue k (x - z) (-a) := by
      simpa [g, sub_eq_add_neg] using ha
    rw [ha', hn]
  have hsplit (a b : E) :
      (∫ z, localDiagonal U D A a z * leviValue k (x - z) b ∂μ) =
        ∫ z in D, formValue (A z) a * leviValue g z b ∂μ := by
    rw [← integral_indicator hD.measurableSet]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hzD : z ∈ D
    · by_cases hzU : z ∈ U
      · simp [localDiagonal, hzU, hzD, he]
      · have hzG : z ∉ tsupport g := fun hh => hzU (hgs hh)
        have hzder : z ∉ tsupport (fderiv ℝ g) := fun hh => hzG ((tsupport_fderiv_subset ℝ) hh)
        have hz0 := fderiv_of_notMem_tsupport ℝ hzder
        have hL : leviValue g z b = 0 := by simp [leviValue, secondReal, hz0]
        simp [localDiagonal, hzU, hzD, ← he, hL]
    · simp [localDiagonal, hzD]
  have hv := (diagonal_integrable (μ := μ) hi hU hD v).locallyIntegrable
  have hw := (diagonal_integrable (μ := μ) hi hU hD w).locallyIntegrable
  rw [slide_levi hv hkC hkc, slide_levi hw hkC hkc]
  change (∫ z, localDiagonal U D A v z * leviValue k (x - z) w ∂μ) =
    ∫ z, localDiagonal U D A w z * leviValue k (x - z) v ∂μ
  rw [hsplit v w, hsplit w v]
  exact weak_exchange hi h hg hgc hgs v w

end KahlerExtension
