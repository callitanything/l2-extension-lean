module

public import KahlerExtension.Foundations.Weak.Bar
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integration by parts for compactly supported Lipschitz functions

Lemma 3.1(b) of the manuscript. The integral of a directional derivative of
the compactly supported product vanishes. This uses the ambient additive
Haar measure of the intrinsic coordinate space of the section.
-/

public section

open MeasureTheory Complex Set Filter Topology
open scoped NNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {K : ℝ≥0}

/-- For a real Lipschitz function with compact support, the derivative in a fixed direction `v` is
integrable and has integral zero. -/
theorem real_directional_integral {f : E → ℝ}
    (hf : LipschitzWith K f) (hc : HasCompactSupport f) (v : E) :
    Integrable (fun x => fderiv ℝ f x v) μ ∧
      (∫ x, fderiv ℝ f x v ∂μ) = 0 := by
  have hae : (fun x => lineDeriv ℝ f x v) =ᵐ[μ] (fun x => fderiv ℝ f x v) := by
    filter_upwards [hf.ae_differentiableAt (μ := μ)] with x hx
    exact hx.lineDeriv_eq_fderiv
  have hl : LocallyIntegrable (fun x => fderiv ℝ f x v) μ :=
    (hf.locallyIntegrable_lineDeriv v).congr hae
  have hsupp : tsupport (fun x => fderiv ℝ f x v) ⊆ tsupport f := tsupport_fderiv_apply_subset ℝ v
  have hi : Integrable (fun x => fderiv ℝ f x v) μ :=
    (integrableOn_iff_integrable_of_support_subset ((subset_tsupport _).trans hsupp)).mp
      (hl.integrableOn_isCompact hc)
  refine ⟨hi, ?_⟩
  have hparts := LipschitzWith.integral_lineDeriv_mul_eq (μ := μ)
    (LipschitzWith.const (1 : ℝ)) hf hc (-v)
  have hzero : (∫ x, lineDeriv ℝ f x v ∂μ) = 0 := by
    have hz (x : E) : lineDeriv ℝ (fun _ : E => (1 : ℝ)) x (-v) = 0 := by
      rw [(differentiableAt_const (1 : ℝ)).lineDeriv_eq_fderiv]
      simp
    simpa only [hz, zero_mul, integral_zero, lineDeriv_neg, neg_neg, mul_one] using hparts.symm
  exact (integral_congr_ae hae.symm).trans hzero

/-- For a complex-valued Lipschitz function with compact support, the real derivative in a fixed
direction `v` is integrable and has integral zero. -/
theorem complex_directional_integral {f : E → ℂ}
    (hf : LipschitzWith K f) (hc : HasCompactSupport f) (v : E) :
    Integrable (fun x => fderiv ℝ f x v) μ ∧
      (∫ x, fderiv ℝ f x v ∂μ) = 0 := by
  have hrL : LipschitzWith (‖Complex.reCLM‖₊ * K) (fun x => (f x).re) := Complex.reCLM.lipschitzWith.comp hf
  have hiL : LipschitzWith (‖Complex.imCLM‖₊ * K) (fun x => (f x).im) := Complex.imCLM.lipschitzWith.comp hf
  have hrs : HasCompactSupport (fun x => (f x).re) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_comp_subset (map_zero Complex.reCLM) f)
  have his : HasCompactSupport (fun x => (f x).im) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_comp_subset (map_zero Complex.imCLM) f)
  obtain ⟨hrint, hrzero⟩ := real_directional_integral (μ := μ) hrL hrs v
  obtain ⟨hiint, hizero⟩ := real_directional_integral (μ := μ) hiL his v
  have hae : (fun x => fderiv ℝ f x v) =ᵐ[μ]
      (fun x => (fderiv ℝ (fun y => (f y).re) x v : ℂ) +
        I * (fderiv ℝ (fun y => (f y).im) x v : ℂ)) := by
    filter_upwards [hf.ae_differentiableAt (μ := μ)] with x hx
    have hr := (Complex.reCLM.hasFDerivAt.comp x hx.hasFDerivAt).fderiv
    have hi := (Complex.imCLM.hasFDerivAt.comp x hx.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => (f y).re) x = Complex.reCLM.comp (fderiv ℝ f x) at hr
    change fderiv ℝ (fun y => (f y).im) x = Complex.imCLM.comp (fderiv ℝ f x) at hi
    rw [hr, hi]
    simpa [mul_comm] using (Complex.re_add_im (fderiv ℝ f x v)).symm
  have hj : Integrable (fun x => (fderiv ℝ (fun y => (f y).re) x v : ℂ) +
      I * (fderiv ℝ (fun y => (f y).im) x v : ℂ)) μ :=
    hrint.ofReal.add (hiint.ofReal.const_mul I)
  refine ⟨hj.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae]
  change (∫ x, ((fderiv ℝ (fun y => (f y).re) x v : ℂ) +
    I * (fderiv ℝ (fun y => (f y).im) x v : ℂ)) ∂μ) = 0
  rw [integral_add (f := fun x => (fderiv ℝ (fun y => (f y).re) x v : ℂ))
    (g := fun x => I * (fderiv ℝ (fun y => (f y).im) x v : ℂ)) hrint.ofReal (hiint.ofReal.const_mul I),
    integral_const_mul]
  have hrc : (∫ x, (fderiv ℝ (fun y => (f y).re) x v : ℂ) ∂μ) = 0 := by
    rw [integral_complex_ofReal]
    simp [hrzero]
  have hic : (∫ x, (fderiv ℝ (fun y => (f y).im) x v : ℂ) ∂μ) = 0 := by
    rw [integral_complex_ofReal]
    simp [hizero]
  rw [hrc, hic]
  simp

/-- For a complex-valued Lipschitz function `f` with compact support and a fixed direction `v`,
the function `barD f x v` of `x` is integrable and has integral zero. -/
theorem barD_integral {f : E → ℂ}
    (hf : LipschitzWith K f) (hc : HasCompactSupport f) (v : E) :
    Integrable (fun x => barD f x v) μ ∧ (∫ x, barD f x v ∂μ) = 0 := by
  obtain ⟨hv, hv0⟩ := complex_directional_integral (μ := μ) hf hc v
  obtain ⟨hw, hw0⟩ := complex_directional_integral (μ := μ) hf hc (I • v)
  constructor
  · exact hv.add (hw.const_mul I)
  · simp only [barD, integral_add hv (hw.const_mul I), integral_const_mul, hv0, hw0,
      mul_zero, add_zero]

end KahlerExtension
