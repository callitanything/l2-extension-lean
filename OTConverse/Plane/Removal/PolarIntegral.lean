module

public import KahlerExtension.Foundations.AffineSection.Volume
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! # A polar-coordinate lower bound on an annulus -/

public section
noncomputable section

open Complex Metric Set MeasureTheory Filter Topology
open scoped ENNReal
open KahlerExtension

namespace OTConverse

/-- The integral over a positive polar rectangle is bounded by the integral over the plane. -/
theorem polar_rectangle_integral_le {F : ℂ → ℝ} (hF : Continuous F)
    (hc : HasCompactSupport F) (hF0 : ∀ z, 0 ≤ F z) {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) :
    (∫ p in (Ioc a b ×ˢ Ioo (-Real.pi) Real.pi),
      p.1 * F (Complex.polarCoord.symm p)) ≤ ∫ z, F z ∂complexVolume ℂ := by
  let A : Set (ℝ × ℝ) := Ioc a b ×ˢ Ioo (-Real.pi) Real.pi
  let H : ℝ × ℝ → ℝ := fun p => p.1 * F (Complex.polarCoord.symm p)
  have hpol : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  have hH : Continuous H := continuous_fst.mul (hF.comp hpol)
  have hAi : IntegrableOn H A := by
    have hcompact : IsCompact (Icc a b ×ˢ Icc (-Real.pi) Real.pi) := isCompact_Icc.prod isCompact_Icc
    apply (hH.continuousOn.integrableOn_compact hcompact).mono_set
    intro p hp
    exact ⟨⟨le_of_lt hp.1.1, hp.1.2⟩, ⟨le_of_lt hp.2.1, le_of_lt hp.2.2⟩⟩
  have hFint : Integrable F (complexVolume ℂ) := hF.integrable_of_hasCompactSupport hc
  have hAnon : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict A, 0 ≤ H p := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp
    exact mul_nonneg (le_of_lt (ha.trans hp.1.1)) (hF0 _)
  have hsub : A ⊆ polarCoord.target := by
    intro p hp
    rw [polarCoord_target]
    exact ⟨ha.trans hp.1.1, hp.2⟩
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hF0)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hAi hAnon,
    ofReal_integral_eq_lintegral_ofReal hFint (Filter.Eventually.of_forall hF0)]
  change (∫⁻ p in A, ENNReal.ofReal (p.1 * F (Complex.polarCoord.symm p))) ≤
    ∫⁻ z, ENNReal.ofReal (F z)
  rw [← Complex.lintegral_comp_polarCoord_symm]
  calc
    _ = ∫⁻ p in A, ENNReal.ofReal p.1 * ENNReal.ofReal (F (Complex.polarCoord.symm p)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp
      exact ENNReal.ofReal_mul (le_of_lt (ha.trans hp.1.1))
    _ ≤ ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * ENNReal.ofReal (F (Complex.polarCoord.symm p)) :=
      lintegral_mono_set hsub


/-- A uniform lower bound on circle integrals yields a positive lower bound for the planar integral. -/
theorem polar_integral_lower_bound {F : ℂ → ℝ} (hF : Continuous F)
    (hc : HasCompactSupport F) (hF0 : ∀ z, 0 ≤ F z) {a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hc0 : 0 ≤ c)
    (hcircle : ∀ r ∈ Ioc a b, c ≤ ∫ t in (-Real.pi)..Real.pi, F (circleMap 0 r t)) :
    (b - a) * (a * c) ≤ ∫ z, F z ∂complexVolume ℂ := by
  let A : Set (ℝ × ℝ) := Ioc a b ×ˢ Ioo (-Real.pi) Real.pi
  let H : ℝ × ℝ → ℝ := fun p => p.1 * F (Complex.polarCoord.symm p)
  have hpol : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  have hH : Continuous H := continuous_fst.mul (hF.comp hpol)
  have hAi : IntegrableOn H A := by
    have hcompact : IsCompact (Icc a b ×ˢ Icc (-Real.pi) Real.pi) := isCompact_Icc.prod isCompact_Icc
    apply (hH.continuousOn.integrableOn_compact hcompact).mono_set
    intro p hp
    exact ⟨⟨le_of_lt hp.1.1, hp.1.2⟩, ⟨le_of_lt hp.2.1, le_of_lt hp.2.2⟩⟩
  have hprod : Integrable H ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
    exact hAi
  have hFub : (∫ p in A, H p) =
      ∫ r in Ioc a b, ∫ t in Ioo (-Real.pi) Real.pi, H (r, t) := by
    change (∫ p, H p ∂(volume : Measure (ℝ × ℝ)).restrict (Ioc a b ×ˢ Ioo (-Real.pi) Real.pi)) = _
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact integral_prod H hprod
  have hpmap (r t : ℝ) : Complex.polarCoord.symm (r, t) = circleMap 0 r t := by
    simp [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]
  have hangle (r : ℝ) (hr : r ∈ Ioc a b) :
      a * c ≤ ∫ t in Ioo (-Real.pi) Real.pi, H (r, t) := by
    have hh := hcircle r hr
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hh
    have heq : (∫ t in Ioo (-Real.pi) Real.pi, F (circleMap 0 r t)) =
        ∫ t in Ioc (-Real.pi) Real.pi, F (circleMap 0 r t) :=
      setIntegral_congr_set Ioo_ae_eq_Ioc
    have hr0 : 0 ≤ r := le_of_lt (ha.trans hr.1)
    calc
      a * c ≤ r * c := mul_le_mul_of_nonneg_right hr.1.le hc0
      _ ≤ r * ∫ t in Ioo (-Real.pi) Real.pi, F (circleMap 0 r t) := by
        rw [heq]
        exact mul_le_mul_of_nonneg_left hh hr0
      _ = ∫ t in Ioo (-Real.pi) Real.pi, H (r, t) := by
        simp only [H, hpmap, integral_const_mul]
  have hconst : IntegrableOn (fun _ : ℝ => a * c) (Ioc a b) volume := by
    exact integrableOn_const (by simp)
  have hmono : (∫ _ in Ioc a b, a * c) ≤
      ∫ r in Ioc a b, ∫ t in Ioo (-Real.pi) Real.pi, H (r, t) := by
    apply integral_mono_ae hconst hprod.integral_prod_left
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hangle r hr
  have hrect : (b - a) * (a * c) ≤ ∫ p in A, H p := by
    rw [hFub]
    simpa [integral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab] using hmono
  exact hrect.trans (polar_rectangle_integral_le hF hc hF0 ha hab)

end OTConverse
