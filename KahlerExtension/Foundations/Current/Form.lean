module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The size of a nonnegative Hermitian form in one direction

The trace in Lemma 3.1(b) of the manuscript controls all prescribed
directions on the section. We use the real part of the operator form,
so nonnegativity of this part already suffices.
-/

@[expose] public section

noncomputable section

open Complex
open scoped InnerProductSpace

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {m : ℕ} {A : E →L[ℂ] E}

/-- Quadratic form of the Hermitian operator in complex Hilbert coordinates. -/
def formValue (A : E →L[ℂ] E) (v : E) : ℝ := (⟪v, A v⟫_ℂ).re

/-- The quadratic form of an operator scales by |a|² when the vector is multiplied by the complex
number `a`. -/
theorem formValue_smul (A : E →L[ℂ] E) (a : ℂ) (v : E) :
    formValue A (a • v) = Complex.normSq a * formValue A v := by
  simp only [formValue, map_smul, inner_smul_left, inner_smul_right]
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- For an operator with nonnegative quadratic form, the value at `v` is at most ‖v‖² times the sum
of the values on an orthonormal basis. -/
theorem formValue_le_trace (b : OrthonormalBasis (Fin m) ℂ E)
    (hp : ∀ w, 0 ≤ formValue A w) (v : E) :
    formValue A v ≤ ‖v‖ ^ 2 * ∑ j, formValue A (b j) := by
  have hsum1 : (∑ j, ⟪v, b j⟫_ℂ * ⟪b j, A v⟫_ℂ) = ⟪v, A v⟫_ℂ :=
    b.sum_inner_mul_inner v (A v)
  have hsum2 : (∑ j, ⟪b j, v⟫_ℂ * ⟪v, A (b j)⟫_ℂ) = ⟪v, A v⟫_ℂ := by
    have hx := congrArg (fun z => ⟪v, A z⟫_ℂ) (b.sum_repr' v)
    simpa only [map_sum, map_smul, inner_sum, inner_smul_right, mul_comm] using hx
  have hnorm : (∑ j, ⟪v, b j⟫_ℂ * ⟪b j, v⟫_ℂ) = (‖v‖ ^ 2 : ℂ) := by
    rw [b.sum_inner_mul_inner, inner_self_eq_norm_sq_to_K]
    rfl
  have hnon : 0 ≤ ∑ j, formValue A (((‖v‖ ^ 2 : ℝ) : ℂ) • b j - ⟪v, b j⟫_ℂ • v) :=
    Finset.sum_nonneg (fun j _ => hp _)
  have hexp : (∑ j, ⟪((‖v‖ ^ 2 : ℝ) : ℂ) • b j - ⟪v, b j⟫_ℂ • v,
      A (((‖v‖ ^ 2 : ℝ) : ℂ) • b j - ⟪v, b j⟫_ℂ • v)⟫_ℂ) =
      ((‖v‖ ^ 2 : ℝ) : ℂ)^2 * (∑ j, ⟪b j, A (b j)⟫_ℂ) -
      ((‖v‖ ^ 2 : ℝ) : ℂ) * ⟪v, A v⟫_ℂ := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, starRingEnd_apply]
    simp only [Complex.star_def, Complex.conj_ofReal, inner_conj_symm]
    simp_rw [show ∀ j, (↑(‖v‖ ^ 2) : ℂ) * ((↑(‖v‖ ^ 2) : ℂ) * ⟪b j, A (b j)⟫_ℂ -
       ⟪b j, v⟫_ℂ * ⟪v, A (b j)⟫_ℂ) - ⟪v, b j⟫_ℂ *
       ((↑(‖v‖ ^ 2) : ℂ) * ⟪b j, A v⟫_ℂ - ⟪b j, v⟫_ℂ * ⟪v, A v⟫_ℂ) =
       (↑(‖v‖ ^ 2) : ℂ)^2 * ⟪b j, A (b j)⟫_ℂ -
       (↑(‖v‖ ^ 2) : ℂ) * (⟪b j, v⟫_ℂ * ⟪v, A (b j)⟫_ℂ) -
       (↑(‖v‖ ^ 2) : ℂ) * (⟪v, b j⟫_ℂ * ⟪b j, A v⟫_ℂ) +
       (⟪v, b j⟫_ℂ * ⟪b j, v⟫_ℂ) * ⟪v, A v⟫_ℂ from by intro j; ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hsum1, hsum2, hnorm]
    push_cast
    ring
  have hre := congrArg Complex.re hexp
  simp [← Complex.ofReal_pow, formValue] at hre hnon
  by_cases hv : v = 0
  · simp [hv, formValue]
  · have hn : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    change (⟪v, A v⟫_ℂ).re ≤ ‖v‖ ^ 2 * ∑ j, (⟪b j, A (b j)⟫_ℂ).re
    by_contra hc
    have hh := mul_lt_mul_of_pos_left (lt_of_not_ge hc) hn
    nlinarith

end KahlerExtension
