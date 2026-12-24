module

public import KahlerExtension.Foundations.Levi.LeviField
public import KahlerExtension.Foundations.Current.TestValue
public import KahlerExtension.Foundations.Current.RealIdentities

/-!
# Transferring a directional Levi form

Four closedness tests yield the exchange of directions used in
the section mass estimate of Lemma 7.1.
-/

public section

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff InnerProductSpace

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {g : E → ℝ}

/-- An algebraic identity at one point. Four closedness integrands, whose covectors are the second
derivative of g with one argument fixed, combine to 8 (q(v) L(w) - q(w) L(v)). Here q is the
quadratic form of `T` and L is the Levi form of g at `x`. -/
theorem cyclic_levi_identity (T : E →L[ℂ] E) (hg : ContDiff ℝ 2 g) (x v w : E) :
    let t := fun a b => cyclicValue (fderiv ℝ (fderiv ℝ g) x a) T a b (Complex.I • b)
    t w v + t (Complex.I • w) v - t v w - t (Complex.I • v) w =
      8 * (formValue T v * leviValue g x w - formValue T w * leviValue g x v) := by
  have hs : IsSymmSndFDerivAt ℝ g x := hg.contDiffAt.isSymmSndFDerivAt (by simp)
  have hj (a b : E) : realTwoForm T (Complex.I • a) b =
      realTwoForm T (Complex.I • b) a := by
    simp [realTwoForm, map_smul, inner_smul_left, inner_smul_right, Complex.mul_im]
    ring
  dsimp only
  simp only [cyclicValue, leviValue, secondReal, realTwoForm_j]
  rw [hs.eq w v, hs.eq w (Complex.I • v), hs.eq (Complex.I • w) v,
    hs.eq (Complex.I • w) (Complex.I • v), realTwoForm_swap T v w,
    realTwoForm_swap T (Complex.I • v) (Complex.I • w), realTwoForm_jj T v w,
    hj v w]
  ring

end KahlerExtension
