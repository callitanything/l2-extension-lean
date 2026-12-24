module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A directional Cauchy–Riemann operator

For Lemma 3.1(b) of the manuscript we test against all real directions v.
The operator is twice the usual conjugate Wirtinger derivative. The factor
drops out in the homogeneous equation. The order of the two directions
and the sign of the imaginary unit matter in the product formula.
-/

@[expose] public section

noncomputable section

open Complex Filter Set Topology MeasureTheory

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Twice the antiholomorphic differential evaluated at a real vector. -/
def barD (f : E → ℂ) (x v : E) : ℂ :=
  fderiv ℝ f x v + I * fderiv ℝ f x (I • v)

variable {f g : E → ℂ} {x : E}

/-- Functions that agree in a neighborhood of `x` have the same `barD` at `x`. -/
theorem barD_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) (v : E) :
    barD f x v = barD g x v := by
  simp only [barD, h.fderiv_eq]

/-- If `f` vanishes in a neighborhood of `x`, then `barD f x v = 0`. -/
theorem barD_of_eventually_zero (h : f =ᶠ[𝓝 x] 0) (v : E) :
    barD f x v = 0 := by
  rw [barD_of_eventuallyEq h]
  simp [barD]

/-- The product rule for `barD`, for two functions that are real differentiable at `x`. -/
theorem barD_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    barD (fun y => f y * g y) x v = barD f x v * g x + f x * barD g x v := by
  simp [barD, fderiv_fun_mul hf hg]
  ring

/-- If `f` is complex differentiable at `x`, then `barD f x v = 0` for every `v`. -/
theorem barD_eq_zero (hf : DifferentiableAt ℂ f x) (v : E) : barD f x v = 0 := by
  rw [barD, hf.fderiv_restrictScalars ℝ]
  change (fderiv ℂ f x) v + I * (fderiv ℂ f x) (I • v) = 0
  rw [map_smul]
  simp [smul_eq_mul, ← mul_assoc]

/-- For a real-valued function `χ`, the real part of `barD χ x v` is the derivative of `χ` in the
direction `v`, and the imaginary part is the derivative in the direction `i v`. -/
theorem barD_ofReal {χ : E → ℝ} (hχ : DifferentiableAt ℝ χ x) (v : E) :
    barD (fun y => (χ y : ℂ)) x v =
      (fderiv ℝ χ x v : ℂ) + I * (fderiv ℝ χ x (I • v) : ℂ) := by
  have hder : fderiv ℝ (fun y => (χ y : ℂ)) x =
      Complex.ofRealCLM.comp (fderiv ℝ χ x) := by
    exact (Complex.ofRealCLM.hasFDerivAt.comp x hχ.hasFDerivAt).fderiv
  simp [barD, hder]

/-- For a real-valued function `χ`, the squared modulus of `barD χ x v` is the sum of the squares
of the derivatives of `χ` in the directions `v` and `i v`. -/
theorem norm_barD_ofReal_sq {χ : E → ℝ} (hχ : DifferentiableAt ℝ χ x) (v : E) :
    ‖barD (fun y => (χ y : ℂ)) x v‖ ^ 2 =
      (fderiv ℝ χ x v) ^ 2 + (fderiv ℝ χ x (I • v)) ^ 2 := by
  rw [barD_ofReal hχ, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

end KahlerExtension
