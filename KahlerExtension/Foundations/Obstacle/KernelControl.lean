module

public import KahlerExtension.Foundations.Obstacle.DilatedAverage
public import KahlerExtension.Foundations.Levi.LeviContinuous

/-!
# The fixed kernel applied to a local remainder

Only a uniform bound on the unit ball is needed after dilation
in the proof of Lemma 2.2.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {g f : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] {M : ℝ}
  {k : E → ℝ}

/-- If two continuous functions differ by at most `M` on the closed unit ball, then the Levi forms
at the origin of their convolutions with a kernel `k` supported in that ball differ in the
direction `v` by at most `M` times the integral of the absolute value of the Levi form of `k` in
the direction `v`. -/
theorem slide_levi_error (hf : Continuous f) (hg : Continuous g)
    (hk : IsAverageKernel μ 1 k) (v : E) (hM : 0 ≤ M)
    (he : ∀ z ∈ closedBall (0 : E) 1, |f z - g z| ≤ M) :
    |leviValue (slide μ f k) 0 v - leviValue (slide μ g k) 0 v| ≤
      M * ∫ z, |leviValue k (-z) v| ∂μ := by
  let L : E → ℝ := fun z => leviValue k z v
  have hLcont : Continuous L := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hh := leviValue_continuousAt (p := z) (hk.2.1.of_le (by simp)).contDiffAt v
    exact ContinuousAt.comp (f := fun z : E => (z, v)) (x := z) hh
      (continuousAt_id.prodMk continuousAt_const)
  have hLs : tsupport L ⊆ tsupport k := by
    apply closure_minimal _ (isClosed_tsupport k)
    intro z hz
    by_contra hz'
    have hd : z ∉ tsupport (fderiv ℝ k) := fun hh => hz' ((tsupport_fderiv_subset ℝ) hh)
    have hdd : fderiv ℝ (fderiv ℝ k) z = 0 := fderiv_of_notMem_tsupport ℝ hd
    apply hz
    simp [L, leviValue, secondReal, hdd]
  have hLc : HasCompactSupport L := hk.2.2.1.of_isClosed_subset (isClosed_tsupport L) hLs
  let Q : E → ℝ := fun z => L (-z)
  have hQc : HasCompactSupport Q := by
    have hh := hLc.comp_homeomorph (Homeomorph.subLeft (0 : E))
    convert hh using 1; funext z; simp [Q]
  have hQ : Continuous Q := hLcont.comp continuous_neg
  have hQi : Integrable Q μ := hQ.integrable_of_hasCompactSupport hQc
  have hfi : Integrable (fun z => f z * Q z) μ := (hf.mul hQ).integrable_of_hasCompactSupport hQc.mul_left
  have hgi : Integrable (fun z => g z * Q z) μ := (hg.mul hQ).integrable_of_hasCompactSupport hQc.mul_left
  have hpoint (z : E) : |(f z - g z) * Q z| ≤ M * |Q z| := by
    by_cases hz : -z ∈ tsupport k
    · have hzball : z ∈ closedBall (0 : E) 1 := by
        have hh := hk.2.2.2.1 hz
        simpa [mem_closedBall, dist_eq_norm] using hh
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (he z hzball) (abs_nonneg _)
    · have hzL : -z ∉ tsupport L := fun h => hz (hLs h)
      have hzQ : Q z = 0 := by
        change L (-z) = 0
        exact image_eq_zero_of_notMem_tsupport hzL
      calc
        _ = 0 := by simp [hzQ]
        _ ≤ _ := mul_nonneg hM (abs_nonneg _)
  have hI : Integrable (fun z => (f z - g z) * Q z) μ := by
    convert hfi.sub hgi using 1
    funext z
    simp only [Pi.sub_apply]
    ring
  have hbound := integral_mono hI.abs (hQi.abs.const_mul M) hpoint
  rw [slide_levi hf.locallyIntegrable hk.2.1 hk.2.2.1,
    slide_levi hg.locallyIntegrable hk.2.1 hk.2.2.1]
  have heq : slide μ f (fun z => leviValue k z v) 0 - slide μ g (fun z => leviValue k z v) 0 =
      ∫ z, (f z - g z) * Q z ∂μ := by
    unfold slide
    simp only [zero_sub]
    rw [← integral_sub hfi hgi]
    congr 1
    funext z
    dsimp [Q, L]
    ring
  rw [heq]
  calc
    _ ≤ ∫ z, |(f z - g z) * Q z| ∂μ := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (fun z => (f z - g z) * Q z))
    _ ≤ ∫ z, M * |Q z| ∂μ := hbound
    _ = _ := by rw [integral_const_mul]

end KahlerExtension
