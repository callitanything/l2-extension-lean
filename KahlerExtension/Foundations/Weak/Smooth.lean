module

public import KahlerExtension.Foundations.Weak.Equation
public import KahlerExtension.Foundations.Weak.Strong
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Local holomorphy of regularizations

For Lemma 3.1(b) of the manuscript. This step works with a globally locally
integrable function satisfying the weak equation on B. For data given
only on B one first truncates outside a compact neighborhood.
-/

public section

open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped Convolution

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {B : Set E} {u : E → ℂ} {k : E → ℝ} {x : E} {r : ℝ}

/-- Let `u` be locally integrable on the whole space and satisfy the weak Cauchy–Riemann equation
on `B`, and let `k` be a real kernel of class `C¹` with compact support in the closed ball of
radius `r` about the origin. If `closedBall x r ⊆ B`, then the convolution of `k` and `u` is
complex differentiable at `x`. -/
theorem WeakCR.differentiableAt_convolution (hw : WeakCR μ B u)
    (hu : LocallyIntegrable u μ) (hk : ContDiff ℝ 1 k) (hc : HasCompactSupport k)
    (hs : tsupport k ⊆ closedBall (0 : E) r) (hx : closedBall x r ⊆ B) :
    DifferentiableAt ℂ (k ⋆[lsmul ℝ ℝ, μ] u) x := by
  let ψ : E → ℂ := fun y => (k (x - y) : ℂ)
  have hψ : ContDiff ℝ 1 ψ := by
    exact Complex.ofRealCLM.contDiff.comp (hk.comp (contDiff_const.sub contDiff_id))
  have hsupport : tsupport ψ ⊆ closedBall x r := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hkne : k (x - y) ≠ 0 := by
      intro hz
      apply hy
      simp [ψ, hz]
    have hz := hs (subset_tsupport k hkne)
    simp only [mem_closedBall, dist_zero_right] at hz
    simp only [mem_closedBall, dist_eq_norm]
    simpa [norm_sub_rev] using hz
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hcompact : HasCompactSupport ψ :=
    (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport ψ) hsupport
  have hweak := hw.2 ψ hψ hcompact (hsupport.trans hx)
  let L : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (lsmul ℝ ℝ).flip
  have hder := hc.hasFDerivAt_convolution_right L hu hk x
  have hder' : HasFDerivAt (k ⋆[lsmul ℝ ℝ, μ] u)
      ((u ⋆[L.precompR E, μ] fderiv ℝ k) x) x := by
    change HasFDerivAt (u ⋆[(lsmul ℝ ℝ).flip, μ] k) _ x at hder
    rw [convolution_flip] at hder
    exact hder
  apply differentiableAt_of_barD_eq_zero hder'.differentiableAt
  intro v
  have hψder (y w : E) : fderiv ℝ ψ y w = -(fderiv ℝ k (x - y) w : ℂ) := by
    have hkder := (hk.differentiable (by norm_num)).differentiableAt (x := x - y) |>.hasFDerivAt
    have hsder : HasFDerivAt (fun z : E => x - z) (-ContinuousLinearMap.id ℝ E) y := by
      have ht := (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id y)
      change HasFDerivAt (fun z : E => x - z) (0 - ContinuousLinearMap.id ℝ E) y at ht
      simpa only [zero_sub] using ht
    have hh := Complex.ofRealCLM.hasFDerivAt.comp y (hkder.comp y hsder)
    change HasFDerivAt ψ _ y at hh
    have he := hh.fderiv
    simpa [ψ] using congrArg (fun q : E →L[ℝ] ℂ => q w) he
  have hbar (y : E) : barD ψ y v =
      -((fderiv ℝ k (x-y) v : ℂ) + Complex.I * (fderiv ℝ k (x-y) (Complex.I • v) : ℂ)) := by
    simp [barD, hψder]
    ring
  have hcder := hc.fderiv ℝ
  have hcont := hk.continuous_fderiv (by norm_num)
  have happ (w : E) := convolution_precompR_apply L hu hcder hcont x w
  have hInt (w : E) : Integrable (fun y => (fderiv ℝ k (x-y) w) • u y) μ := by
    have hcontw : Continuous (fun y => fderiv ℝ k y w) := hcont.clm_apply continuous_const
    have hi := (hc.fderiv_apply ℝ w).convolutionExists_right L hu hcontw x
    simpa [ConvolutionExistsAt, L] using hi
  rw [barD, hder'.fderiv]
  simp_rw [happ, convolution_def]
  have hv := hweak v
  simp_rw [hbar] at hv
  have hfun : (fun y => u y * -((fderiv ℝ k (x-y) v : ℂ) +
      Complex.I * (fderiv ℝ k (x-y) (Complex.I • v) : ℂ))) =
      (fun y => -((fderiv ℝ k (x-y) v) • u y +
        Complex.I * ((fderiv ℝ k (x-y) (Complex.I • v)) • u y))) := by
    funext y
    simp only [Complex.real_smul]
    ring
  rw [hfun, integral_neg, integral_add (hInt v) ((hInt (Complex.I • v)).const_mul Complex.I),
    integral_const_mul] at hv
  simp only [L, flip_apply, lsmul_apply]
  exact neg_eq_zero.mp hv

end KahlerExtension
