module

public import OTConverse.Separation.OneScale.Glue
public import OTConverse.Separation.OneScale.HolomorphicReal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Plurisubharmonic strip functions -/

public section

noncomputable section

open Set Filter Topology
open scoped Classical
open KahlerExtension

namespace OTConverse

/-- The cosine is nonpositive in the two bands between a quarter and a half turn. -/
theorem strip_cos_nonpos {t : ℝ} (hlo : Real.pi / 2 ≤ |t|) (hhi : |t| ≤ Real.pi) :
    Real.cos t ≤ 0 := by
  have h : Real.cos |t| ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hlo (by linarith [Real.pi_pos])
  simpa using h

/-- The real part of the exponential used to define a strip has the sign of a cosine. -/
theorem strip_exp_re (lbd : ℝ) (z : ℂ) :
    (Complex.exp (-(lbd : ℂ) * Complex.I * z)).re =
      Real.exp (lbd * z.im) * Real.cos (lbd * z.re) := by
  rw [Complex.exp_re]
  congr 1 <;> simp [Complex.mul_re, Complex.mul_im]

end OTConverse
