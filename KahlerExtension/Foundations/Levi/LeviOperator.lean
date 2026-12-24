module

public import KahlerExtension.Foundations.Current.Grad

/-!
# Representing a Levi form by a complex linear operator

The operator depends real linearly on a real bilinear form. The
normalization gives precisely the Levi value on the diagonal in
the application of Lemma 6.1(a) to smooth weights in Lemma 6.3.
-/

public section

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- There is a real linear map L from real bilinear forms H on `E` to complex linear operators such
that the real part of ⟨L(H) v, w⟩ is (H(v, w) + H(iv, iw)) / 4. For the second derivative H of a
function, the value at v = w is its Levi form. -/
theorem exists_levi_operator (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] :
    ∃ L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℂ] E),
      ∀ (H : E →L[ℝ] E →L[ℝ] ℝ) (v w : E),
      (inner ℂ ((L H) v) w).re = (H v w + H (Complex.I • v) (Complex.I • w)) / 4 := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let R := fun (H : E →L[ℝ] E →L[ℝ] ℝ) (v : E) => (InnerProductSpace.toDual ℝ E).symm (H v)
  have Radd (H : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) : R H (v + w) = R H v + R H w := by
    simp [R, map_add]
  have Rsmul (H : E →L[ℝ] E →L[ℝ] ℝ) (t : ℝ) (v : E) : R H (t • v) = t • R H v := by
    simp [R, map_smul]
  let F := fun (H : E →L[ℝ] E →L[ℝ] ℝ) (v : E) =>
    (1 / 4 : ℝ) • (R H v - Complex.I • R H (Complex.I • v))
  have Fadd (H : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) : F H (v + w) = F H v + F H w := by
    simp only [F, smul_add, Radd]
    module
  have Fsmul (H : E →L[ℝ] E →L[ℝ] ℝ) (t : ℝ) (v : E) : F H (t • v) = t • F H v := by
    simp only [F, smul_comm Complex.I t, Rsmul, smul_sub]
    module
  have FI (H : E →L[ℝ] E →L[ℝ] ℝ) (v : E) : F H (Complex.I • v) = Complex.I • F H v := by
    simp only [F, smul_smul, Complex.I_mul_I, neg_one_smul, smul_sub,
      smul_comm Complex.I (1 / 4 : ℝ)]
    have hr : R H (-v) = -R H v := by simp [R]
    rw [hr]
    simp [smul_neg]
    abel
  let Q : (E →L[ℝ] E →L[ℝ] ℝ) → E →ₗ[ℂ] E := fun H =>
    { toFun := F H
      map_add' := Fadd H
      map_smul' := by
        intro c v
        have hc (w : E) : c • w = c.re • w + c.im • (Complex.I • w) := by
          nth_rw 1 [← Complex.re_add_im c]
          rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
        rw [hc v, Fadd, Fsmul, Fsmul, FI]
        change _ = c • F H v
        rw [hc] }
  let Qc : (E →L[ℝ] E →L[ℝ] ℝ) → (E →L[ℂ] E) :=
    fun H => (Q H).toContinuousLinearMap
  let LL : (E →L[ℝ] E →L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℂ] E) :=
    { toFun := Qc
      map_add' := by
        intro H K
        ext v
        simp [Qc, Q, F, R, map_add, smul_sub, smul_add]
        module
      map_smul' := by
        intro t H
        ext v
        simp [Qc, Q, F, R, map_smul, smul_sub, smul_comm Complex.I t]
        module }
  refine ⟨(LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ) (F' := E →L[ℂ] E)) LL, ?_⟩
  intro H v w
  change (inner ℂ (F H v) w).re = _
  have hR (v w : E) : (inner ℂ (R H v) w).re = H v w := by
    change RCLike.re (inner ℂ (R H v) w) = H v w
    rw [← real_inner_eq_re_inner (𝕜 := ℂ)]
    exact InnerProductSpace.toDual_symm_apply
  have hR' := hR (Complex.I • v) (Complex.I • w)
  simp [F, ← Complex.coe_smul, inner_smul_left, inner_smul_right, inner_sub_left,
    Complex.mul_re, Complex.mul_im] at hR' ⊢
  linarith [hR v w]

end KahlerExtension
