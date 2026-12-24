module

public import KahlerExtension.Foundations.Levi.Levi
public import KahlerExtension.Foundations.Current.Closed
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The field associated with the real Hessian

The real two-form is half the alternating derivative of a first
derivative composed with the complex structure. Its diagonal is
twice the Levi value, as required by Lemma 6.3.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f : E → ℝ}

/-- Let L be a linear map from real bilinear forms to complex linear operators with the property
stated in `exists_levi_operator`, and let f be smooth. The operator field obtained by applying L to
the second derivative of f is smooth, its quadratic form is the Levi form of f, and its real
two-form is given by the stated combination of second derivatives. -/
theorem levi_field (L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℂ] E))
    (hL : ∀ (H : E →L[ℝ] E →L[ℝ] ℝ) (v w : E),
      (inner ℂ ((L H) v) w).re = (H v w + H (Complex.I • v) (Complex.I • w)) / 4) (hf : ContDiff ℝ ∞ f) :
    let T := fun z => L (fderiv ℝ (fderiv ℝ f) z)
    ContDiff ℝ ∞ T ∧
    (∀ z v, formValue (T z) v = leviValue f z v) ∧
    (∀ z v w, realTwoForm (T z) v w =
      (fderiv ℝ (fderiv ℝ f) z w (Complex.I • v) -
        fderiv ℝ (fderiv ℝ f) z v (Complex.I • w)) / 2) := by
  dsimp only
  have hH : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  refine ⟨by simpa only [Function.comp_def] using L.contDiff.comp hH, ?_, ?_⟩
  · intro z v
    have hh := hL (fderiv ℝ (fderiv ℝ f) z) v v
    simp only [formValue, leviValue, secondReal]
    have heq : (inner ℂ v ((L (fderiv ℝ (fderiv ℝ f) z)) v)).re =
        (inner ℂ ((L (fderiv ℝ (fderiv ℝ f) z)) v) v).re := by
      change RCLike.re (inner ℂ v _) = RCLike.re (inner ℂ _ v)
      exact inner_re_symm _ _
    rw [heq]
    exact hh
  · intro z v w
    let H := fderiv ℝ (fderiv ℝ f) z
    have hsym : ∀ v w, H v w = H w v := by
      intro v w
      exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w
    have hv := hL H v (Complex.I • w)
    have hw := hL H w (Complex.I • v)
    have hv' : (inner ℂ w ((L H) v)).im =
        (H v (Complex.I • w) - H (Complex.I • v) w) / 4 := by
      simp [inner_smul_right, Complex.mul_re, smul_smul] at hv
      have hi := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) ((L H) v) w)
      simp only [Complex.conj_im] at hi
      linarith
    have hw' : (inner ℂ v ((L H) w)).im =
        (H w (Complex.I • v) - H (Complex.I • w) v) / 4 := by
      simp [inner_smul_right, Complex.mul_re, smul_smul] at hw
      have hi := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) ((L H) w) v)
      simp only [Complex.conj_im] at hi
      linarith
    change (inner ℂ v ((L H) w)).im - (inner ℂ w ((L H) v)).im = _
    rw [hw', hv']
    rw [hsym (Complex.I • w) v, hsym (Complex.I • v) w]
    ring

end KahlerExtension
