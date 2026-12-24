module

public import KahlerExtension.Foundations.Current.ClassicalForm
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Classical closedness of the Levi form

Use the symmetry of the second derivative of the first derivative.
This is the closure condition needed for the smooth approximations
in Lemma 6.3.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f : E → ℝ}

/-- Let f be smooth, and let `T` be an operator field whose real two-form is given by the second
derivative of f through the stated formula, as for the Levi form of f. Then `T` is closed on every
set. -/
theorem isClassicallyClosed_of_levi {T : E → E →L[ℂ] E}
    (hf : ContDiff ℝ ∞ f) (hT : (∀ z v w, realTwoForm (T z) v w =
      (fderiv ℝ (fderiv ℝ f) z w (Complex.I • v) -
        fderiv ℝ (fderiv ℝ f) z v (Complex.I • w)) / 2)) (D : Set E) :
    IsClassicallyClosed D T := by
  let H : E → E →L[ℝ] ℝ := fderiv ℝ f
  have hH : ContDiff ℝ 2 H := hf.fderiv_right (by simp)
  have hHd : Differentiable ℝ (fderiv ℝ H) :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hthird (z a b k : E) :
      fderiv ℝ (fun y => fderiv ℝ H y a b) z k =
        fderiv ℝ (fderiv ℝ H) z k a b := by
    have hj : DifferentiableAt ℝ (fun y => fderiv ℝ H y a) z :=
      (hHd z).clm_apply (differentiableAt_const a)
    rw [fderiv_clm_apply hj (differentiableAt_const b)]
    simp only [add_apply]
    rw [fderiv_clm_apply (hHd z) (differentiableAt_const a)]
    simp
  have hsym (z a b c : E) :
      fderiv ℝ (fderiv ℝ H) z a b c = fderiv ℝ (fderiv ℝ H) z b a c := by
    have hs := (hH.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
    exact congrArg (fun A : E →L[ℝ] ℝ => A c) (hs a b)
  have hcoef (z a b k : E) :
      fderiv ℝ (fun y => realTwoForm (T y) a b) z k =
        (fderiv ℝ (fderiv ℝ H) z k b (Complex.I • a) -
          fderiv ℝ (fderiv ℝ H) z k a (Complex.I • b)) / 2 := by
    have he : (fun y => realTwoForm (T y) a b) =
        (fun y => (fderiv ℝ H y b (Complex.I • a) -
          fderiv ℝ H y a (Complex.I • b)) / 2) := funext (fun y => hT y a b)
    rw [he]
    have hba : DifferentiableAt ℝ (fun y => fderiv ℝ H y b (Complex.I • a)) z :=
      ((hHd z).clm_apply (differentiableAt_const b)).clm_apply (differentiableAt_const _)
    have hab : DifferentiableAt ℝ (fun y => fderiv ℝ H y a (Complex.I • b)) z :=
      ((hHd z).clm_apply (differentiableAt_const a)).clm_apply (differentiableAt_const _)
    rw [show (fun y => (fderiv ℝ H y b (Complex.I • a) -
        fderiv ℝ H y a (Complex.I • b)) / 2) =
        (fun y => (1 / 2 : ℝ) * (fderiv ℝ H y b (Complex.I • a) -
          fderiv ℝ H y a (Complex.I • b))) by funext y; ring]
    change fderiv ℝ (fun y => (1 / 2 : ℝ) *
      ((fun y => fderiv ℝ H y b (Complex.I • a)) -
        (fun y => fderiv ℝ H y a (Complex.I • b))) y) z k = _
    rw [fderiv_const_mul (hba.sub hab), fderiv_sub hba hab]
    simp only [smul_apply, smul_eq_mul, sub_apply]
    rw [hthird, hthird]
    ring
  intro z hz v w t
  rw [hcoef, hcoef, hcoef]
  have h1 := hsym z v t (Complex.I • w)
  have h2 := hsym z v w (Complex.I • t)
  have h3 := hsym z w t (Complex.I • v)
  linarith

end KahlerExtension
