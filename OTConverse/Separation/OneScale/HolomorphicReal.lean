module

public import KahlerExtension.Foundations.Levi.LeviHarmonic
public import KahlerExtension.Foundations.Plurisubharmonic.LeviPSH

/-! # Real parts of holomorphic functions -/

public section

noncomputable section

open Set
open KahlerExtension

namespace OTConverse

/-- The real part of a complex-differentiable function has zero Levi form, provided it is
real twice continuously differentiable. -/
theorem levi_real_part {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {h : E → ℂ} (hh : Differentiable ℂ h)
    (hs : ContDiff ℝ 2 (fun z => (h z).re)) (x v : E) :
    leviValue (fun z => (h z).re) x v = 0 := by
  have hd : Differentiable ℂ (fun z : ℂ => h (x + z • v)) := by
    apply hh.comp
    fun_prop
  have hl := leviValue_real_part (hd.analyticAt 0)
  have ht := leviValue_line (p := x) hs.contDiffAt v
  rw [← ht]
  exact hl

end OTConverse
