module

public import KahlerExtension.Foundations.MongeAmpere.Mass

/-!
# Comparison of Monge-Ampere masses

The segment between two tests is differentiated under the integral. The
derivative has a sign by one integration by parts, since the weight is an
increasing function of the difference of the potentials.
-/

@[expose] public section

noncomputable section

open Set Matrix Finset Filter Topology MeasureTheory Metric Polynomial
open scoped ContDiff InnerProductSpace ComplexOrder ComplexConjugate

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {S : Set E} {m : ℕ}
  {f g u w : E → ℝ} {c : ℝ}

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
/-- Differentiation under the integral for determinants of a pencil. -/
theorem hasDerivAt_integral_det {A T : E → Matrix (Fin m) (Fin m) ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hA : Continuous A) (hT : Continuous T)
    (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ z, f z * (A z + (s : ℂ) • T z).det.re ∂μ)
      (∫ z, f z * tracePair (A z + (s : ℂ) • T z).adjugate (T z) ∂μ) s := by
  obtain ⟨L, hL⟩ := exists_interpolation (Fintype.card (Fin m) + 1)
  let N := Fintype.card (Fin m) + 1
  have hfC : Continuous (fun z => (f z : ℂ)) := Complex.continuous_ofReal.comp hf
  have hfCc : HasCompactSupport (fun z => (f z : ℂ)) := hfc.comp_left (g := Complex.ofReal) (by simp)
  let J : Fin N → ℂ := fun i => ∫ z, (f z : ℂ) * (A z + (((i : ℕ) : ℝ) : ℂ) • T z).det ∂μ
  have hdc (t : ℂ) : Continuous (fun z => (A z + t • T z).det) :=
    (hA.add (hT.const_smul t)).matrix_det
  have hi (t : ℂ) : Integrable (fun z => (f z : ℂ) * (A z + t • T z).det) μ :=
    (hfC.mul (hdc t)).integrable_of_hasCompactSupport hfCc.mul_right
  have hdet (t : ℝ) (z : E) : (A z + (t : ℂ) • T z).det =
      ∑ i : Fin N, (A z + (((i : ℕ) : ℝ) : ℂ) • T z).det * (L i).eval (t : ℂ) := by
    have h := congrArg (Polynomial.eval (t : ℂ)) (hL _ (detPoly_degree (A z) (T z)))
    simpa only [eval_finsetSum, eval_mul, eval_C, detPoly_eval] using h
  have hder (t : ℝ) (z : E) : ((A z + (t : ℂ) • T z).adjugate * T z).trace =
      ∑ i : Fin N, (A z + (((i : ℕ) : ℝ) : ℂ) • T z).det * (L i).derivative.eval (t : ℂ) := by
    rw [← detPoly_derivative]
    have h := congrArg (fun q => Polynomial.eval (t : ℂ) (derivative q))
      (hL _ (detPoly_degree (A z) (T z)))
    simpa only [derivative_sum, derivative_C_mul, eval_finsetSum, eval_mul, eval_C,
      detPoly_eval] using h
  have hsum (b : Fin N → ℂ) : ∫ z, (f z : ℂ) *
      ∑ i : Fin N, (A z + (((i : ℕ) : ℝ) : ℂ) • T z).det * b i ∂μ = ∑ i, J i * b i := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [integral_finsetSum _ (fun i _ => (hi _).mul_const (b i))]
    simp only [integral_mul_const, J]
  have hF (t : ℝ) : ∫ z, f z * (A z + (t : ℂ) • T z).det.re ∂μ =
      (∑ i, J i * (L i).eval (t : ℂ)).re := by
    rw [← hsum]
    simp only [← hdet]
    have h := integral_re (hi t)
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at h
    exact h
  have hG : ∫ z, f z * tracePair (A z + (s : ℂ) • T z).adjugate (T z) ∂μ =
      (∑ i, J i * (L i).derivative.eval (s : ℂ)).re := by
    rw [← hsum]
    simp only [← hder]
    have hc : Continuous (fun z => ((A z + (s : ℂ) • T z).adjugate * T z).trace) :=
      ((hA.add (hT.const_smul (s : ℂ))).matrix_adjugate.matrix_mul hT).matrix_trace
    have h := integral_re (μ := μ) (f := fun z => (f z : ℂ) *
      ((A z + (s : ℂ) • T z).adjugate * T z).trace)
      ((hfC.mul hc).integrable_of_hasCompactSupport hfCc.mul_right)
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at h
    exact h
  rw [hG]
  simp only [hF]
  have h1 : HasDerivAt (fun t : ℂ => ∑ i, J i * (L i).eval t)
      (∑ i, J i * (L i).derivative.eval (s : ℂ)) (s : ℂ) :=
    HasDerivAt.fun_sum fun i _ => ((L i).hasDerivAt _).const_mul (J i)
  exact h1.real_of_complex

/-- The comparison inequality on a frame of any length. -/
theorem frameMA_comparison (hu : IsUnitLeviTest S u) (hw : IsUnitLeviTest S w)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hf0 : ∀ z, 0 ≤ f z) (hs : tsupport f ⊆ S)
    (hg : ContDiff ℝ ∞ g) (hc : 0 ≤ c)
    (hfg : ∀ z ∈ tsupport f, ∃ t : ℝ, 0 ≤ t ∧ fderiv ℝ f z = t • fderiv ℝ g z)
    (hl : ∀ z ∈ S, ∀ v, c * leviValue w z v ≤ leviValue g z v + leviValue u z v)
    (e : Fin m → E) :
    c ^ m * (∫ z, f z * frameMA e w z ∂μ) ≤ ∫ z, f z * frameMA e u z ∂μ := by
  have hsu := smoothLeviField_spec hu.1
  have hsw := smoothLeviField_spec hw.1
  have hsg := smoothLeviField_spec hg
  have hu1 : ContDiffOn ℝ 1 (smoothLeviField u) univ := (hsu.1.of_le (by simp)).contDiffOn
  have hw1 : ContDiffOn ℝ 1 (smoothLeviField w) univ := (hsw.1.of_le (by simp)).contDiffOn
  let T₀ : E → E →L[ℂ] E := fun z => (0 : E →L[ℂ] E) + c • smoothLeviField w z
  let T : E → E →L[ℂ] E := fun z => T₀ z + (-1 : ℝ) • smoothLeviField u z
  have h0 : ContDiffOn ℝ 1 (fun _ : E => (0 : E →L[ℂ] E)) univ := contDiffOn_const
  have hT₀ : ContDiffOn ℝ 1 T₀ univ := h0.add (hw1.const_smul c)
  have hT : ContDiffOn ℝ 1 T univ := hT₀.add (hu1.const_smul (-1 : ℝ))
  have hT₀c : IsClassicallyClosed univ T₀ :=
    (isClassicallyClosed_const univ 0).line isOpen_univ h0 hw1 hsw.2.1 c
  have hTc : IsClassicallyClosed univ T := hT₀c.line isOpen_univ hT₀ hu1 hsu.2.1 (-1)
  have hTm (z : E) : frameMatrix e (T z) = (c : ℂ) • leviMatrix e w z - leviMatrix e u z := by
    simp only [T, T₀, frameMatrix_line]
    have : frameMatrix e (0 : E →L[ℂ] E) = 0 := by
      ext i j
      simp [frameMatrix]
    rw [this]
    simp [leviMatrix, sub_eq_add_neg]
  have hTcont : Continuous (fun z => frameMatrix e (T z)) := by
    simp only [hTm]
    exact ((frameMatrix_levi_continuous hw.1 e).const_smul (c : ℂ)).sub
      (frameMatrix_levi_continuous hu.1 e)
  let F : ℝ → ℝ := fun s => ∫ z, f z * (leviMatrix e u z + (s : ℂ) • frameMatrix e (T z)).det.re ∂μ
  have hd (s : ℝ) := hasDerivAt_integral_det (μ := μ) hf.continuous hfc
    (frameMatrix_levi_continuous hu.1 e) hTcont s
  have hneg (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      ∫ z, f z * tracePair (leviMatrix e u z + (s : ℂ) • frameMatrix e (T z)).adjugate
        (frameMatrix e (T z)) ∂μ ≤ 0 := by
    have hH : ContDiffOn ℝ 1 (fun z => smoothLeviField u z + s • T z) univ :=
      hu1.add (hT.const_smul s)
    have hcf := isCofactorField_adjugate isOpen_univ hH
      (hsu.2.1.line isOpen_univ hu1 hT hTc s) e
    simp only [frameMatrix_line] at hcf
    have hpsd (z : E) (hz : z ∈ S) :
        (leviMatrix e u z + (s : ℂ) • frameMatrix e (T z)).adjugate.PosSemidef := by
      apply adjugate_posSemidef
      have h1 : leviMatrix e u z + (s : ℂ) • frameMatrix e (T z) =
          ((1 - s : ℝ) : ℂ) • leviMatrix e u z + ((s * c : ℝ) : ℂ) • leviMatrix e w z := by
        rw [hTm]
        push_cast
        module
      rw [h1]
      apply PosSemidef.add
      · exact (hu.leviMatrix_psd e hz).smul (by rw [Complex.zero_le_real]; linarith)
      · exact (hw.leviMatrix_psd e hz).smul (by rw [Complex.zero_le_real]; positivity)
    have hst := hcf.integration_by_parts (μ := μ) isOpen_univ hf hg
      (hfc.inter_right (isClosed_tsupport g)) (subset_univ _)
    have hgrad : 0 ≤ ∫ z, gradPair (leviMatrix e u z + (s : ℂ) • frameMatrix e (T z)).adjugate
        (frameGrad e f z) (frameGrad e g z) ∂μ := by
      apply integral_nonneg
      intro z
      by_cases hz : z ∈ tsupport f
      · obtain ⟨t, ht, he⟩ := hfg z hz
        have h1 : frameGrad e f z = ((t : ℝ) : ℂ) • frameGrad e g z := by
          ext j
          simp only [frameGrad, dzPart, he, Pi.smul_apply, smul_eq_mul]
          simp
          ring
        simp only [h1, gradPair_smul_left]
        exact mul_nonneg ht (gradPair_nonneg (hpsd z (hs hz)) _)
      · simp [frameGrad_zero e hz, gradPair]
    have hle : ∫ z, f z * tracePair (leviMatrix e u z + (s : ℂ) • frameMatrix e (T z)).adjugate
        (frameMatrix e (T z)) ∂μ ≤ ∫ z, f z * tracePair
          (leviMatrix e u z + (s : ℂ) • frameMatrix e (T z)).adjugate
            (frameMatrix e (smoothLeviField g z)) ∂μ := by
      apply integral_mono _ hst.1
      · intro z
        dsimp only
        by_cases hz : z ∈ tsupport f
        · apply mul_le_mul_of_nonneg_left _ (hf0 z)
          apply tracePair_mono (hpsd z (hs hz))
          rw [← frameMatrix_sub]
          apply frameMatrix_posSemidef
          intro v
          have h1 := hl z (hs hz) v
          rw [← hsw.2.2.1, ← hsg.2.2.1, ← hsu.2.2.1] at h1
          have h2 : formValue (smoothLeviField g z - T z) v = formValue (smoothLeviField g z) v +
              formValue (smoothLeviField u z) v - c * formValue (smoothLeviField w z) v := by
            simp [T, T₀, formValue, inner_sub_right, inner_add_right, ← Complex.coe_smul,
              inner_smul_right]
            ring
          rw [h2]
          linarith
        · simp [image_eq_zero_of_notMem_tsupport hz]
      · exact weight_integrable hf.continuous hfc (subset_univ _)
          (tracePair_continuousOn hcf.continuousOn hTcont.continuousOn)
    rw [hst.2.2] at hle
    linarith
  have hanti : AntitoneOn F (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun s _ => (hd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hd s).differentiableAt.differentiableWithinAt
    · intro s hsI
      rw [interior_Icc] at hsI
      rw [(hd s).deriv]
      exact hneg s hsI.1.le hsI.2.le
  have h := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hF0 : F 0 = ∫ z, f z * frameMA e u z ∂μ := by simp [F, frameMA]
  have hF1 : F 1 = c ^ m * ∫ z, f z * frameMA e w z ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [hTm]
    have : leviMatrix e u z + ((1 : ℝ) : ℂ) • ((c : ℂ) • leviMatrix e w z - leviMatrix e u z) =
        (c : ℂ) • leviMatrix e w z := by simp
    rw [this, det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    unfold frameMA
    ring
  rw [hF0, hF1] at h
  exact h

end KahlerExtension
