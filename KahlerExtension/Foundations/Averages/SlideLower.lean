module

public import KahlerExtension.Foundations.Averages.Slide
public import KahlerExtension.Foundations.Plurisubharmonic.Regular

/-!
# Local submean bound for a positive kernel

The function may be unbounded or irregular outside the region
under consideration in Lemma 3.4(b).
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal
open scoped Convolution

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {U : Set E} {u : E → ℝ} {M : ℝ} {μ : Measure E}
  [μ.IsAddHaarMeasure] {r : ℝ} {k : E → ℝ} {x : E}

/-- Let u be measurable, and on the open set `U` plurisubharmonic with values in [0, M]. Let k be a
nonnegative smooth kernel of integral one, supported in the closed ball of radius `r` about 0 and
invariant under multiplication by complex numbers of modulus one. If the closed ball of radius `r`
about `x` lies in `U`, then `u x` is at most the average of u at `x`. -/
theorem le_slide (hU : IsOpen U) (hu : IsPSHOn (fun z => (u z : EReal)) U)
    (hum : Measurable u) (hb : ∀ z ∈ U, u z ∈ Icc (0 : ℝ) M)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (hs : tsupport k ⊆ closedBall (0 : E) r) (hp : ∀ z, 0 ≤ k z)
    (hi : (∫ y, k y ∂μ) = 1)
    (hrot : ∀ a : ℂ, ‖a‖ = 1 → ∀ y : E, k (a • y) = k y)
    (hr : 0 < r) (hx : closedBall x r ⊆ U) :
    u x ≤ slide μ u k x := by
  let q : E → ℝ := U.indicator u
  have hxm : x ∈ U := hx (mem_closedBall_self hr.le)
  have hqeq (z : E) (hz : z ∈ U) : q z = u z := indicator_of_mem hz u
  have hqm : Measurable q := hum.indicator hU.measurableSet
  have hqbound (z : E) : ‖q z‖ ≤ max M 0 := by
    by_cases hz : z ∈ U
    · rw [hqeq z hz, Real.norm_eq_abs, abs_of_nonneg (hb z hz).1]
      exact (hb z hz).2.trans (le_max_left M 0)
    · simp only [q, indicator_of_notMem hz, norm_zero]
      exact le_max_right M 0
  have hmean (w : E) (hw : ‖w‖ ≤ r) : q x ≤ circleShift q w x := by
    have hdisc : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • w ∈ U := by
      intro a ha
      apply hx
      have hh : ‖a • w‖ ≤ r := by
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg w) ha).trans hw
      simpa [mem_closedBall, dist_eq_norm] using hh
    have hreal := real_circle_le hU hu (fun z hz => (hb z hz).2) hdisc
    have he : circleShift q w x = circleShift u w x := by
      unfold circleShift
      apply integral_congr_ae
      filter_upwards with a
      exact hqeq _ (hdisc (a : ℂ) (by simp))
    rw [hqeq x hxm, he]
    exact hreal
  have hbound := le_rotational_average hk.continuous hc hp hs hi hrot hqm hqbound hmean
  have he : (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] q) x = slide μ u k x := by
    rw [convolution_lsmul_swap]
    change (∫ z, k (x - z) * q z ∂μ) = ∫ z, u z * k (x - z) ∂μ
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ U
    · rw [hqeq z hz, mul_comm]
    · have hnot : x - z ∉ tsupport k := by
        intro hh
        have hh' := hs hh
        have hnorm : ‖x - z‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hh'
        apply hz
        apply hx
        simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hnorm
      simp [image_eq_zero_of_notMem_tsupport hnot]
  rw [hqeq x hxm, he] at hbound
  exact hbound

end KahlerExtension
