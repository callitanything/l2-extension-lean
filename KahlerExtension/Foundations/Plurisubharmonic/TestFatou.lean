module

public import KahlerExtension.Foundations.Plurisubharmonic.Fatou
public import KahlerExtension.Foundations.Plurisubharmonic.TestShift

/-!
# A local mass bound from a supermean inequality

The auxiliary estimate used in Lemma 7.1 is local. Only almost-everywhere
positivity of the circular loss near the test function is needed, and
only its limit on the smooth locus inside the smaller ball.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {u : E → ℝ} {x : E} {R : ℝ}

/-- Let `u ≥ 0` be integrable and measurable, and suppose that for each `‖w‖ < R` the inequality
`circleShift u w z ≤ u z` holds at almost every `z ∈ ball x R`. Let `S` be a measurable subset of
`ball x (R / 2)` and `v` a direction such that at every `z ∈ S` the quotient
`(u z - circleShift u (t v) z) / t²` tends to `q z` as `t` tends to zero from above. Then the
positive part of `q` has finite integral over `S`. -/
theorem lintegral_lt_top_of_circle_loss (hu : Integrable u μ) (hm : Measurable u)
    (h0 : ∀ z, 0 ≤ u z) (hR : 0 < R)
    (hmean : ∀ w : E, ‖w‖ < R → ∀ᵐ z ∂μ, z ∈ ball x R → circleShift u w z ≤ u z)
    {S : Set E} (hS : MeasurableSet S) (hs : S ⊆ ball x (R / 2))
    (v : E) {q : E → ℝ}
    (hl : ∀ z ∈ S, Tendsto (fun t : ℝ => (u z - circleShift u (t • v) z) / t ^ 2)
      (𝓝[>] 0) (𝓝 (q z))) :
    (∫⁻ z in S, ENNReal.ofReal (q z) ∂μ) < ∞ := by
  let η := ballTest x R
  let f : ℝ → E → ℝ := fun t z => η z * (u z - circleShift u (t • v) z) / t ^ 2
  have hi (t : ℝ) : Integrable (f t) μ := (integrable_test_diff hu hm x R (t • v)).div_const _
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t • v‖ < R := by
    have ht : Continuous (fun t : ℝ => ‖t • v‖) := (continuous_id.smul continuous_const).norm
    exact eventually_nhdsWithin_of_eventually_nhds (ht.continuousAt.eventually_lt_const (by simpa using hR))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ z ∂μ, 0 ≤ f t z := by
    filter_upwards [hsmall] with t ht
    filter_upwards [hmean (t • v) ht] with z hz
    by_cases hzball : z ∈ ball x R
    · exact div_nonneg (mul_nonneg (ballTest_mem x R z).1 (sub_nonneg.mpr (hz hzball))) (sq_nonneg t)
    · simp [f, η, ballTest_zero hR hzball]
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, (∫ z, f t z ∂μ) ≤ ‖v‖ ^ 2 * ∫ z, u z ∂μ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have hbound := integral_test_diff_le hu hm h0 x R (t • v)
    have hn : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow]
    rw [hn] at hbound
    change (∫ z, (η z * (u z - circleShift u (t • v) z)) / t ^ 2 ∂μ) ≤ _
    rw [integral_div]
    apply (div_le_iff₀ (sq_pos_of_pos ht0)).2
    nlinarith
  have hl' : ∀ z ∈ S, ∃ l, η z * q z ≤ l ∧ Tendsto (fun t => f t z) (𝓝[>] 0) (𝓝 l) := by
    intro z hz
    refine ⟨η z * q z, le_rfl, ?_⟩
    simpa only [f, mul_div_assoc] using (tendsto_const_nhds.mul (hl z hz) :
      Tendsto (fun t => η z * ((u z - circleShift u (t • v) z) / t ^ 2)) (𝓝[>] 0) (𝓝 (η z * q z)))
  have hfin := lintegral_bound_of_local_limit hS hi hp hb hl'
  have hc : 0 < 2 / R ^ 2 := by positivity
  have hpoint : ∀ z ∈ S, ENNReal.ofReal (q z) ≤ ENNReal.ofReal (2 / R ^ 2) * ENNReal.ofReal (η z * q z) := by
    intro z hz
    have hη : R ^ 2 / 2 ≤ η z := ballTest_lower hR (hs hz)
    by_cases hq : 0 ≤ q z
    · rw [← ENNReal.ofReal_mul hc.le]
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_le_mul_of_nonneg_right hη hq
      have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
      field_simp
      nlinarith
    · have hq0 : q z ≤ 0 := le_of_not_ge hq
      simp [ENNReal.ofReal_of_nonpos hq0]
  have hmajor : (∫⁻ z in S, ENNReal.ofReal (q z) ∂μ) ≤
      ENNReal.ofReal (2 / R ^ 2) * ∫⁻ z in S, ENNReal.ofReal (η z * q z) ∂μ := by
    rw [← lintegral_const_mul' _ _ (by simp)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with z hz
    exact hpoint z hz
  exact lt_of_le_of_lt hmajor (ENNReal.mul_lt_top (by simp) (lt_of_le_of_lt hfin ENNReal.ofReal_lt_top))

end KahlerExtension
