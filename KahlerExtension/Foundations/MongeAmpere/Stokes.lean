module

public import KahlerExtension.Foundations.MongeAmpere.Frame
public import KahlerExtension.Foundations.MongeAmpere.SmoothMA
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Stokes' formula on a complex frame

For a divergence free matrix field the trace against the Levi matrix of a
smooth function is integrated by parts once. No boundary term occurs since
the supports of the two functions meet in a compact set.
-/

@[expose] public section

noncomputable section

open Set Matrix Finset Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace ComplexOrder ComplexConjugate

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {N K : Set E} {m : ℕ} {e : Fin m → E} {C : E → Matrix (Fin m) (Fin m) ℂ} {f g : E → ℝ}

/-- The real part of the trace of a product. -/
def tracePair (A B : Matrix (Fin m) (Fin m) ℂ) : ℝ := ((A * B).trace).re

/-- The real part of the sesquilinear form of a matrix. -/
def gradPair (A : Matrix (Fin m) (Fin m) ℂ) (p q : Fin m → ℂ) : ℝ := (star q ⬝ᵥ (A *ᵥ p)).re

/-- For a Hermitian matrix the form `gradPair` is symmetric in its two vectors. -/
theorem gradPair_symm {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) (p q : Fin m → ℂ) :
    gradPair A p q = gradPair A q p := by
  unfold gradPair
  have h : star (star q ⬝ᵥ (A *ᵥ p)) = star p ⬝ᵥ (A *ᵥ q) := by
    rw [star_dotProduct, star_star, star_mulVec, hA.eq, dotProduct_comm, dotProduct_mulVec]
    rw [dotProduct_comm]
  rw [← h]
  simp

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [BorelSpace E] in
/-- A function that is continuous on `N` and vanishes outside a compact subset of `N` is
integrable. -/
theorem integrable_of_compact_support {F : Type*} [NormedAddCommGroup F] [OpensMeasurableSpace E]
    {h : E → F}
    (hK : IsCompact K) (hKN : K ⊆ N) (hc : ContinuousOn h N) (h0 : ∀ z ∉ K, h z = 0) :
    Integrable h μ :=
  ((hc.mono hKN).integrableOn_compact hK).integrable_of_forall_notMem_eq_zero h0

/-- The (1,0) derivative in a fixed direction of a continuously differentiable complex function with
compact support is integrable, with integral zero. -/
theorem integral_dzC_eq_zero {F : E → ℂ} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (v : E) :
    Integrable (fun z => dzC F z v) μ ∧ ∫ z, dzC F z v ∂μ = 0 := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hi (w : E) : Integrable (fun z => fderiv ℝ F z w) μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const
    · exact hc.fderiv_apply ℝ w
  have h0 (w : E) : ∫ z, fderiv ℝ F z w ∂μ = 0 := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (𝕜 := ℂ)
      (f := fun _ : E => (1 : ℂ)) (g := F) (v := w)
      (by simp) (by simpa using hi w)
      (by simpa using hF.continuous.integrable_of_hasCompactSupport hc)
      (fun x _ => differentiableAt_const _) (fun x _ => hd x)
    simpa using h
  unfold dzC
  refine ⟨((hi v).sub ((hi _).const_mul _)).div_const 2, ?_⟩
  rw [integral_div, integral_sub (hi v) ((hi _).const_mul _), integral_const_mul, h0, h0]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Levi matrix of a smooth function on a frame is continuous. -/
theorem frameMatrix_levi_continuous (hg : ContDiff ℝ ∞ g) (e : Fin m → E) :
    Continuous (fun z => frameMatrix e (smoothLeviField g z)) := by
  apply continuous_matrix
  intro j k
  have h := (frameMatrix_entry_contDiffOn (N := univ)
    (((smoothLeviField_spec hg).1.of_le (by simp)).contDiffOn) e j k).continuousOn
  simpa only [continuousOn_univ] using h

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Levi matrix of a smooth function vanishes outside the closed support of the function. -/
theorem frameMatrix_levi_zero (hg : ContDiff ℝ ∞ g) (e : Fin m → E) {z : E}
    (hz : z ∉ tsupport g) : frameMatrix e (smoothLeviField g z) = 0 := by
  have h1 : fderiv ℝ (fderiv ℝ g) z = 0 := by
    apply fderiv_of_notMem_tsupport
    exact fun h => hz (tsupport_fderiv_subset ℝ h)
  ext j k
  rw [frameMatrix_apply, (smoothLeviField_spec hg).2.2.2, (smoothLeviField_spec hg).2.2.2, h1]
  simp

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- The frame gradient of a function vanishes outside its closed support. -/
theorem frameGrad_zero (e : Fin m → E) {z : E} (hz : z ∉ tsupport f) :
    frameGrad e f z = 0 := by
  ext j
  simp [frameGrad, dzPart, fderiv_of_notMem_tsupport ℝ hz]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- The frame gradient of a continuously differentiable function is continuous. -/
theorem frameGrad_continuous (hf : ContDiff ℝ 1 f) (e : Fin m → E) :
    Continuous (fun z => frameGrad e f z) := by
  apply continuous_pi
  intro j
  have h : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  unfold frameGrad dzPart
  have h1 (v : E) : Continuous (fun z => ((fderiv ℝ f z v : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (h.clm_apply continuous_const)
  exact ((h1 _).sub (continuous_const.mul (h1 _))).div_const 2

/-- **Integration by parts** for a divergence free matrix field `C` on an open set `N`. The
intersection of the supports of f and g is assumed to be compact and contained in `N`. The integral
of f times the trace of `C` against the Levi matrix of g is minus the integral of the form
`gradPair` of `C` on the frame gradients of f and g, and both integrands are integrable. -/
theorem IsCofactorField.integration_by_parts (hC : IsCofactorField N e C) (hN : IsOpen N)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ ∞ g)
    (hk : IsCompact (tsupport f ∩ tsupport g)) (hs : tsupport f ∩ tsupport g ⊆ N) :
    Integrable (fun z => f z * tracePair (C z) (frameMatrix e (smoothLeviField g z))) μ ∧
    Integrable (fun z => gradPair (C z) (frameGrad e f z) (frameGrad e g z)) μ ∧
    ∫ z, f z * tracePair (C z) (frameMatrix e (smoothLeviField g z)) ∂μ =
      - ∫ z, gradPair (C z) (frameGrad e f z) (frameGrad e g z) ∂μ := by
  let L : E → Matrix (Fin m) (Fin m) ℂ := fun z => frameMatrix e (smoothLeviField g z)
  let X : E → ℂ := fun z => (f z : ℂ) * (C z * L z).trace
  let Y : E → ℂ := fun z => star (frameGrad e g z) ⬝ᵥ (C z *ᵥ frameGrad e f z)
  let Φ : Fin m → Fin m → E → ℂ := fun k j z =>
    (f z : ℂ) * C z k j * conj (frameGrad e g z k)
  have hCc : ContinuousOn C N := by
    apply continuousOn_pi.mpr
    intro k
    apply continuousOn_pi.mpr
    intro j
    exact (hC.smooth k j).continuousOn
  have hq (k : Fin m) : ContDiff ℝ 1 (fun z => conj (frameGrad e g z k)) := by
    have hg2 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by simp)
    unfold frameGrad dzPart
    have h1 (v : E) : ContDiff ℝ 1 (fun z => ((fderiv ℝ g z v : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hg2.clm_apply contDiff_const)
    exact Complex.conjCLE.contDiff.comp
      (((h1 _).sub (contDiff_const.mul (h1 _))).div_const 2)
  have hfC : ContDiff ℝ 1 (fun z => (f z : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hoff {z : E} (hz : z ∉ tsupport f ∩ tsupport g) : z ∉ tsupport f ∨ z ∉ tsupport g := by
    by_contra h
    push Not at h
    exact hz h
  have hΦ0 (k j : Fin m) {z : E} (hz : z ∉ tsupport f ∩ tsupport g) : Φ k j z = 0 := by
    rcases hoff hz with h | h
    · simp [Φ, image_eq_zero_of_notMem_tsupport h]
    · simp [Φ, frameGrad_zero e h]
  have hKcl : IsClosed (tsupport f ∩ tsupport g) := hk.isClosed
  have hΦ (k j : Fin m) : ContDiff ℝ 1 (Φ k j) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport f ∩ tsupport g
    · exact (hfC.contDiffAt.mul ((hC.smooth k j).contDiffAt (hN.mem_nhds (hs hz)))).mul
        (hq k).contDiffAt
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hKcl.isOpen_compl.mem_nhds hz] with w hw
      exact hΦ0 k j hw
  have hΦc (k j : Fin m) : HasCompactSupport (Φ k j) :=
    HasCompactSupport.intro hk fun z hz => hΦ0 k j hz
  have hX0 (z : E) (hz : z ∉ tsupport f ∩ tsupport g) : X z = 0 := by
    rcases hoff hz with h | h
    · simp [X, image_eq_zero_of_notMem_tsupport h]
    · simp [X, L, frameMatrix_levi_zero hg e h]
  have hY0 (z : E) (hz : z ∉ tsupport f ∩ tsupport g) : Y z = 0 := by
    rcases hoff hz with h | h
    · simp [Y, frameGrad_zero e h]
    · simp [Y, frameGrad_zero e h]
  have hXi : Integrable X μ := by
    apply integrable_of_compact_support hk hs _ hX0
    have hL : ContinuousOn L N := (frameMatrix_levi_continuous hg e).continuousOn
    rw [continuousOn_iff_continuous_domRestrict] at hL hCc ⊢
    exact ((hfC.continuous.comp continuous_subtypeVal)).mul (hCc.matrix_mul hL).matrix_trace
  have hYi : Integrable Y μ := by
    apply integrable_of_compact_support hk hs _ hY0
    have h1 := (frameGrad_continuous (hg.of_le (by simp)) e).continuousOn (s := N)
    have h2 := (frameGrad_continuous hf e).continuousOn (s := N)
    rw [continuousOn_iff_continuous_domRestrict] at h1 h2 hCc ⊢
    exact h1.star.dotProduct (hCc.matrix_mulVec h2)
  have hpoint (z : E) : X z + Y z = ∑ k, ∑ j, dzC (Φ k j) z (e j) := by
    by_cases hz : z ∈ tsupport f ∩ tsupport g
    · have hzN := hs hz
      have hder (k j : Fin m) : dzC (Φ k j) z (e j) =
          (f z : ℂ) * (C z k j * L z j k) +
          conj (frameGrad e g z k) * (C z k j * frameGrad e f z j) +
          (f z : ℂ) * conj (frameGrad e g z k) * dzC (fun w => C w k j) z (e j) := by
        have d1 := (hfC.differentiable (by norm_num) z)
        have d2 : DifferentiableAt ℝ (fun w => C w k j) z :=
          ((hC.smooth k j).differentiableOn (by norm_num) z hzN).differentiableAt
            (hN.mem_nhds hzN)
        have d3 := ((hq k).differentiable (by norm_num) z)
        have hfd (v : E) : fderiv ℝ (fun w => (f w : ℂ)) z v = (fderiv ℝ f z v : ℂ) := by
          have := (Complex.ofRealCLM.hasFDerivAt.comp z
            (hf.differentiable (by norm_num) z).hasFDerivAt).fderiv
          have h' : (Complex.ofRealCLM ∘ f) = fun w => (f w : ℂ) := rfl
          rw [h'] at this
          rw [this]
          rfl
        have hL := dzC_grad hg e z j k
        have hder' (v : E) : fderiv ℝ (Φ k j) z v =
            (fderiv ℝ f z v : ℂ) * C z k j * conj (frameGrad e g z k) +
            (f z : ℂ) * fderiv ℝ (fun w => C w k j) z v * conj (frameGrad e g z k) +
            (f z : ℂ) * C z k j * fderiv ℝ (fun w => conj (frameGrad e g w k)) z v := by
          have h := ((d1.hasFDerivAt.mul d2.hasFDerivAt).mul d3.hasFDerivAt).fderiv
          change fderiv ℝ (Φ k j) z = _ at h
          rw [h]
          simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hfd, Pi.mul_apply]
          ring
        change _ = (f z : ℂ) * (C z k j * frameMatrix e (smoothLeviField g z) j k) + _ + _
        rw [← hL]
        have hp : frameGrad e f z j = ((fderiv ℝ f z (e j) : ℂ) -
          Complex.I * (fderiv ℝ f z (Complex.I • e j) : ℂ)) / 2 := rfl
        rw [hp]
        simp only [dzC, hder']
        ring
      simp only [hder, Finset.sum_add_distrib]
      have hdiv : ∑ k, ∑ j, (f z : ℂ) * conj (frameGrad e g z k) *
          dzC (fun w => C w k j) z (e j) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        rw [← Finset.mul_sum, hC.div z hzN k, mul_zero]
      rw [hdiv, add_zero]
      simp only [X, Y, trace, diag_apply, Matrix.mul_apply, dotProduct, mulVec, Finset.mul_sum,
        Pi.star_apply]
      rfl
    · rw [hX0 z hz, hY0 z hz]
      symm
      rw [add_zero]
      apply Finset.sum_eq_zero
      intro k _
      apply Finset.sum_eq_zero
      intro j _
      have : z ∉ tsupport (Φ k j) := fun h =>
        hz (closure_minimal (fun w hw => by_contra fun hn =>
          (Function.mem_support.mp hw) (hΦ0 k j hn)) hKcl h)
      simp [dzC, fderiv_of_notMem_tsupport ℝ this]
  have hsum : ∫ z, X z ∂μ + ∫ z, Y z ∂μ = 0 := by
    rw [← integral_add hXi hYi]
    simp only [hpoint]
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _
      (fun j _ => (integral_dzC_eq_zero (hΦ k j) (hΦc k j) (e j)).1))]
    apply Finset.sum_eq_zero
    intro k _
    rw [integral_finsetSum _ (fun j _ => (integral_dzC_eq_zero (hΦ k j) (hΦc k j) (e j)).1)]
    exact Finset.sum_eq_zero fun j _ => (integral_dzC_eq_zero (hΦ k j) (hΦc k j) (e j)).2
  have hXr (z : E) : (X z).re = f z * tracePair (C z) (frameMatrix e (smoothLeviField g z)) := by
    simp [X, L, tracePair]
  refine ⟨?_, hYi.re, ?_⟩
  · simp only [← hXr]
    exact hXi.re
  · have h1 : ∫ z, (X z).re ∂μ = (∫ z, X z ∂μ).re := integral_re hXi
    have h2 : ∫ z, (Y z).re ∂μ = (∫ z, Y z ∂μ).re := integral_re hYi
    simp only [← hXr]
    change ∫ z, (X z).re ∂μ = - ∫ z, (Y z).re ∂μ
    rw [h1, h2, eq_neg_iff_add_eq_zero, ← Complex.add_re, hsum]
    rfl

/-- Two integrations by parts. -/
theorem IsCofactorField.stokes (hC : IsCofactorField N e C) (hN : IsOpen N)
    (hH : ∀ z ∈ N, (C z).IsHermitian)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hk : IsCompact (tsupport f ∩ tsupport g)) (hs : tsupport f ∩ tsupport g ⊆ N) :
    ∫ z, f z * tracePair (C z) (frameMatrix e (smoothLeviField g z)) ∂μ =
      ∫ z, g z * tracePair (C z) (frameMatrix e (smoothLeviField f z)) ∂μ := by
  rw [(hC.integration_by_parts hN (hf.of_le (by simp)) hg hk hs).2.2,
    (hC.integration_by_parts hN (hg.of_le (by simp)) hf (by rwa [inter_comm])
      (by rwa [inter_comm])).2.2]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport f ∩ tsupport g
  · exact gradPair_symm (hH z (hs hz)) _ _
  · have : z ∉ tsupport f ∨ z ∉ tsupport g := by
      by_contra h
      push Not at h
      exact hz h
    rcases this with h | h <;> simp [gradPair, frameGrad_zero e h]

end KahlerExtension
