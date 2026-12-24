module

public import KahlerExtension.Foundations.Weak.Bar

/-!
# From the real differential to complex differentiability

The regularizations used for Lemma 3.1(b) of the manuscript are real
differentiable. Vanishing of the antiholomorphic derivative in all
directions upgrades this to complex differentiability.
-/

public section

open Complex

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : E → ℂ} {x : E}

/-- A function that is real differentiable at `x` and satisfies `barD f x v = 0` for all `v` is
complex differentiable at `x`. -/
theorem differentiableAt_of_barD_eq_zero (hf : DifferentiableAt ℝ f x)
    (h : ∀ v : E, barD f x v = 0) : DifferentiableAt ℂ f x := by
  let L := fderiv ℝ f x
  have hI (v : E) : L (I • v) = I * L v := by
    have hv := h v
    change L v + I * L (I • v) = 0 at hv
    have : I * I = -1 := I_mul_I
    calc
      L (I • v) = -(I * (I * L (I • v))) := by rw [← mul_assoc, this]; simp
      _ = I * L v := by linear_combination -I * hv
  let T : E →L[ℂ] ℂ :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := by
        intro c v
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * I := (re_add_im c).symm
        rw [hc, add_smul, mul_smul]
        simp only [Complex.coe_smul, map_add, map_smul, hI, smul_eq_mul, RingHom.id_apply]
        simp only [Complex.real_smul]
        ring
      cont := L.continuous }
  apply (hasFDerivAt_of_restrictScalars ℝ (f' := T) hf.hasFDerivAt ?_).differentiableAt
  ext v
  rfl

end KahlerExtension
