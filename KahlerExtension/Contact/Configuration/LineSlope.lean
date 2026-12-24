module

public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Transverse real derivatives

At a zero of the defining function in Lemma 5.6 a nonzero
complex derivative of its holomorphic part suffices for strict positivity
in the transverse direction.
-/

public section

noncomputable section

open Set Filter Topology

namespace KahlerExtension

/-- If u(z) = Re h(z) + c near 0 and h has the complex derivative d at 0, then the squares of the
real derivatives of u at 0 in the directions 1 and i have the sum |d|². -/
theorem line_slope_norm {u : ℂ → ℝ} {h : ℂ → ℂ} {d : ℂ} {c : ℝ}
    (hd : HasDerivAt h d 0) (he : u =ᶠ[𝓝 0] (fun z => (h z).re + c)) :
    (fderiv ℝ u 0 1) ^ 2 + (fderiv ℝ u 0 Complex.I) ^ 2 = ‖d‖ ^ 2 := by
  have hh : HasFDerivAt h ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d : ℂ →L[ℂ] ℂ).restrictScalars ℝ) 0 :=
    hd.hasFDerivAt.restrictScalars ℝ
  have hr := (Complex.reCLM.hasFDerivAt.comp 0 hh).add_const c
  have hf : fderiv ℝ u 0 =
      Complex.reCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d : ℂ →L[ℂ] ℂ).restrictScalars ℝ) := by
    rw [he.fderiv_eq]
    exact hr.fderiv
  rw [hf]
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]
  ring

end KahlerExtension
