module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

/-!
# The Levi form on a complex line

For the local potentials of Lemma 7.1, the coefficient of the Levi form is
one fourth the sum of two real second derivatives. Simultaneously rotating
the two real axes does not change that sum.
-/

@[expose] public section

noncomputable section

open Complex

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Real Hessian evaluated twice in the same direction. -/
def secondReal (f : E → ℝ) (x v : E) : ℝ := fderiv ℝ (fderiv ℝ f) x v v

/-- The coefficient of i dz ∧ d z̄ for ζ ↦ f(x + ζ v). -/
def leviValue (f : E → ℝ) (x v : E) : ℝ :=
  (secondReal f x v + secondReal f x (I • v)) / 4

/-- For a real bilinear form H the sum H(v, v) + H(iv, iv) scales by |a|² when `v` is multiplied by
the complex number `a`. No symmetry of H is assumed. -/
theorem real_pair_rotate (H : E →L[ℝ] E →L[ℝ] ℝ) (v : E) (a : ℂ) :
    H (a • v) (a • v) + H (I • a • v) (I • a • v) =
      Complex.normSq a * (H v v + H (I • v) (I • v)) := by
  have ha : a • v = a.re • v + a.im • (I • v) := by
    calc
      a • v = ((a.re : ℂ) + (a.im : ℂ) * I) • v := by rw [Complex.re_add_im]
      _ = a.re • v + a.im • (I • v) := by
        rw [add_smul, mul_smul]
        simp only [Complex.coe_smul]
  have hb : I • a • v = (-a.im) • v + a.re • (I • v) := by
    rw [ha, smul_add, smul_comm I (a.re : ℝ), smul_comm I (a.im : ℝ)]
    simp [smul_smul]
    abel
  rw [hb, ha]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, Complex.normSq_apply]
  ring

/-- The Levi form scales by |a|² when the direction is multiplied by the complex number `a`. -/
theorem leviValue_smul (f : E → ℝ) (x v : E) (a : ℂ) :
    leviValue f x (a • v) = Complex.normSq a * leviValue f x v := by
  unfold leviValue secondReal
  have h := real_pair_rotate (fderiv ℝ (fderiv ℝ f) x) v a
  linarith

end KahlerExtension
