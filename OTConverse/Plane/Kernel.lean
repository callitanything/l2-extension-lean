module

public import KahlerExtension.Foundations.AffineSection.Volume
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The product of two Cauchy kernels

The planar estimate behind Lemma 3.1 of the converse theorem. We integrate a radial
majorant about the nearer of the two poles. Regularizing each denominator by a
positive constant keeps the bound valid on the diagonal before integration.
-/

public section

noncomputable section

open Set Filter Topology Metric MeasureTheory KahlerExtension
open scoped ENNReal

namespace OTConverse

private def profile (d r : ℝ) : ℝ := r⁻¹ * (r + d)⁻¹

private theorem radialIntegral {d R : ℝ} (hd : 0 < d) (hR : 0 < R) :
    (∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (profile d ‖z‖) ∂(complexVolume ℂ)) =
      ENNReal.ofReal (2 * (complexVolume ℂ).real (ball 0 1) *
        (Real.log (R + d) - Real.log d)) := by
  have he : EqOn (fun r : ℝ => r * profile d r) (fun r => (r + d)⁻¹) (Ioo 0 R) := by
    intro r hr
    simp [profile, hr.1.ne']
  have hi : IntegrableOn (fun z : ℂ => profile d ‖z‖) (ball 0 R) (complexVolume ℂ) := by
    rw [integrableOn_fun_norm_addHaar (complexVolume ℂ) (f := profile d), Complex.finrank_real_complex]
    simp only [show 2 - 1 = (1 : ℕ) by decide, pow_one, smul_eq_mul]
    rw [integrableOn_congr_fun he measurableSet_Ioo]
    have hcont : ContinuousOn (fun r : ℝ => (r + d)⁻¹) (Icc 0 R) :=
      (continuousOn_id.add continuousOn_const).inv₀ (fun r hr => (add_pos_of_nonneg_of_pos hr.1 hd).ne')
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnonneg : 0 ≤ᵐ[(complexVolume ℂ).restrict (ball 0 R)] fun z => profile d ‖z‖ := by
    filter_upwards with z
    change 0 ≤ profile d ‖z‖
    unfold profile
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnonneg, ← integral_indicator measurableSet_ball]
  have hball : (ball (0 : ℂ) R).indicator (fun z => profile d ‖z‖) =
      fun z => (Iio R).indicator (profile d) ‖z‖ := by
    ext z
    simp [indicator]
  rw [hball, integral_fun_norm_addHaar (complexVolume ℂ) ((Iio R).indicator (profile d)),
    Complex.finrank_real_complex]
  simp only [show 2 - 1 = (1 : ℕ) by decide, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hie : (fun r : ℝ => r * (Iio R).indicator (profile d) r) =
      (Iio R).indicator (fun r => r * profile d r) := by
    funext r
    simp [indicator]
  rw [hie, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    setIntegral_congr_fun measurableSet_Ioo he, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_comp_add_right (fun r : ℝ => r⁻¹) d, zero_add,
    integral_inv_of_pos hd (by linarith), Real.log_div (by linarith) hd.ne', mul_assoc]

private theorem shiftedRadialIntegral {d R : ℝ} (hd : 0 < d) (hR : 0 < R) (a : ℂ) :
    (∫⁻ z in ball a R, ENNReal.ofReal (profile d (dist z a)) ∂(complexVolume ℂ)) =
      ENNReal.ofReal (2 * (complexVolume ℂ).real (ball 0 1) *
        (Real.log (R + d) - Real.log d)) := by
  rw [← radialIntegral hd hR, ← lintegral_indicator measurableSet_ball,
    ← lintegral_indicator measurableSet_ball,
    ← lintegral_sub_right_eq_self ((ball (0 : ℂ) R).indicator
      (fun z => ENNReal.ofReal (profile d ‖z‖))) a]
  congr 1
  funext z
  simp [indicator, mem_ball, dist_eq_norm]

private theorem profile_le {δ s r d : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (h : r ≤ s) (hd : 0 < d) (hb : d ≤ r + s + δ) :
    (r + δ)⁻¹ * (s + δ)⁻¹ ≤ 3 * profile d r := by
  have hs : 0 < s := hr.trans_le h
  unfold profile
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hb hr.le, mul_le_mul_of_nonneg_left h hr.le]

private theorem profile_integral_le {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    {U : Set ℂ} {a : ℂ} (hU : U ⊆ ball a R) :
    (∫⁻ z in U, ENNReal.ofReal (3 * profile δ (dist z a)) ∂(complexVolume ℂ)) ≤
      ENNReal.ofReal (3 * (2 * (complexVolume ℂ).real (ball 0 1) *
        (Real.log (R + δ) - Real.log δ))) := by
  simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← shiftedRadialIntegral hδ hR a]
  exact mul_le_mul_right (lintegral_mono_set hU) _

/-- The integral of the product of two regularized reciprocal distances grows at
most logarithmically as the poles merge. Here both poles are within distance
`R` of each integration point and at distance at most `R` from one another. -/
theorem reciprocal_product_le {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R)
    {U : Set ℂ} {a b : ℂ} (ha : U ⊆ ball a R) (hb : U ⊆ ball b R)
    (hab : dist a b ≤ R) :
    (∫⁻ z in U, ENNReal.ofReal ((dist z a + δ)⁻¹) *
      ENNReal.ofReal ((dist z b + δ)⁻¹) ∂(complexVolume ℂ)) ≤
      ENNReal.ofReal (12 * (complexVolume ℂ).real (ball 0 1) *
        (Real.log (2 * R) - Real.log (max δ (dist a b)))) := by
  let d := max δ (dist a b)
  have hd : 0 < d := lt_of_lt_of_le hδ (le_max_left _ _)
  have hdR : d ≤ R := max_le hδR hab
  have hR : 0 < R := hδ.trans_le hδR
  let p (a : ℂ) (z : ℂ) := ENNReal.ofReal (3 * profile d (dist z a))
  have hpm : Measurable (p a) := by unfold p profile; fun_prop
  have hn : 0 ≤ 3 * (2 * (complexVolume ℂ).real (ball 0 1) *
      (Real.log (R + d) - Real.log d)) := by
    have := Real.log_le_log hd (by linarith : d ≤ R + d)
    exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (sub_nonneg.mpr this))
  refine le_trans (b := ∫⁻ z in U, p a z + p b z ∂(complexVolume ℂ)) ?_ ?_
  · apply lintegral_mono_ae
    apply ae_restrict_of_ae
    have hne (x : ℂ) : ∀ᵐ z ∂(complexVolume ℂ), z ≠ x := by simp [ae_iff]
    filter_upwards [hne a, hne b] with z hza hzb
    have hx : 0 < dist z a := dist_pos.mpr hza
    have hy : 0 < dist z b := dist_pos.mpr hzb
    have hd' : d ≤ dist z a + dist z b + δ :=
      max_le (by linarith) (by linarith [dist_triangle_left a b z])
    rw [← ENNReal.ofReal_mul (by positivity)]
    rcases le_total (dist z a) (dist z b) with h | h
    · exact le_add_right (ENNReal.ofReal_le_ofReal (profile_le hδ hx h hd hd'))
    · rw [mul_comm]
      exact le_add_left (ENNReal.ofReal_le_ofReal (profile_le hδ hy h hd (by linarith)))
  · rw [lintegral_add_left hpm]
    refine le_trans (add_le_add (profile_integral_le hd hR ha)
      (profile_integral_le hd hR hb)) ?_
    rw [← ENNReal.ofReal_add hn hn]
    apply ENNReal.ofReal_le_ofReal
    have hlog := Real.log_le_log (by positivity : 0 < R + d) (by linarith : R + d ≤ 2 * R)
    change _ ≤ 12 * _ * (Real.log (2 * R) - Real.log d)
    nlinarith [mul_le_mul_of_nonneg_left hlog (measureReal_nonneg (μ := complexVolume ℂ)
      (s := ball 0 1))]

end OTConverse
