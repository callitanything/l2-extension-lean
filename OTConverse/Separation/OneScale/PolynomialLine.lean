module

public import OTConverse.Separation.OneScale.LineSphere
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# A polynomial nonconstant on every complex line

Different powers distinguish the coordinates along a line. The largest degree among the
varying coordinates contributes a nonzero leading coefficient, so no direction produces a
constant restriction.
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped BigOperators Classical

namespace OTConverse

/-- The polynomial obtained by restricting a coordinate plus a weighted sum of distinct
powers to a complex line. -/
def lineBarrierPolynomial {n : ℕ} (a : ℂ) (x v : Fin n → ℂ) (l : Fin n) : ℂ[X] :=
  C (x l) + C (v l) * X + C a * ∑ j : Fin n, (C (x j) + C (v j) * X) ^ (j.val + 2)

/-- The line polynomial represents the coordinate expression. -/
theorem lineBarrierPolynomial_eval {n : ℕ} (a : ℂ) (x v : Fin n → ℂ) (l : Fin n) (t : ℂ) :
    (lineBarrierPolynomial a x v l).eval t = x l + t * v l +
      a * ∑ j : Fin n, (x j + t * v j) ^ (j.val + 2) := by
  simp only [lineBarrierPolynomial, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_finsetSum]
  simp only [mul_comm (v l) t, mul_comm (v _) t]

/-- A linear polynomial has degree at most one, including the constant case. -/
theorem affine_polynomial_degree_le (a b : ℂ) : (C a + C b * X).natDegree ≤ 1 := by
  rw [natDegree_C_add]
  exact (natDegree_mul_le.trans (by simp))

/-- If its direction coefficient is nonzero, an affine polynomial has degree one. -/
theorem affine_polynomial_degree (a b : ℂ) (hb : b ≠ 0) :
    (C a + C b * X).natDegree = 1 := by
  rw [natDegree_C_add, natDegree_C_mul_X _ hb]

/-- The leading coefficient of a nonconstant affine polynomial is its direction coefficient. -/
theorem affine_polynomial_leadingCoeff (a b : ℂ) (hb : b ≠ 0) :
    (C a + C b * X).leadingCoeff = b := by
  rw [leadingCoeff, affine_polynomial_degree _ _ hb]
  simp

/-- If at least one direction coordinate is nonzero, the line polynomial has positive
natural degree at most one more than the number of coordinates. -/
theorem lineBarrierPolynomial_degree {n : ℕ} (a : ℂ) (ha : a ≠ 0)
    (x v : Fin n → ℂ) (l : Fin n) (hv : ∃ j, v j ≠ 0) :
    0 < (lineBarrierPolynomial a x v l).natDegree ∧
      (lineBarrierPolynomial a x v l).natDegree ≤ n + 1 := by
  let S : Finset (Fin n) := univ.filter (fun j => v j ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := hv
    exact ⟨j, by simp [S, hj]⟩
  obtain ⟨k, hkS, hkmax⟩ := S.exists_max_image Fin.val hS
  have hk : v k ≠ 0 := by simpa [S] using hkS
  let F : Fin n → ℂ[X] := fun j => (C (x j) + C (v j) * X) ^ (j.val + 2)
  let B : ℂ[X] := ∑ j, F j
  have hbound (j : Fin n) : (F j).natDegree ≤ j.val + 2 := by
    dsimp [F]
    rw [natDegree_pow]
    nlinarith [affine_polynomial_degree_le (x j) (v j)]
  have hBdeg : B.natDegree ≤ n + 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    have h := hbound j
    have hj := j.isLt
    omega
  have hFcoeff : (F k).coeff (k.val + 2) = v k ^ (k.val + 2) := by
    have hd : (F k).natDegree = k.val + 2 := by
      simp [F, natDegree_pow, affine_polynomial_degree _ _ hk]
    calc
      (F k).coeff (k.val + 2) = (F k).leadingCoeff := by rw [← hd, coeff_natDegree]
      _ = v k ^ (k.val + 2) := by
        change ((C (x k) + C (v k) * X) ^ (k.val + 2)).leadingCoeff = _
        rw [leadingCoeff_pow, affine_polynomial_leadingCoeff _ _ hk]
  have hBcoeff : B.coeff (k.val + 2) = v k ^ (k.val + 2) := by
    dsimp [B]
    rw [finsetSum_coeff]
    rw [Finset.sum_eq_single k]
    · exact hFcoeff
    · intro j _ hjk
      apply coeff_eq_zero_of_natDegree_lt
      by_cases hj : v j = 0
      · have hd : (F j).natDegree = 0 := by simp [F, hj]
        rw [hd]
        omega
      · have hjS : j ∈ S := by simp [S, hj]
        have hjle := hkmax j hjS
        have hne : j.val ≠ k.val := by
          intro he
          exact hjk (Fin.ext he)
        have h := hbound j
        omega
    · simp
  have hbig : 1 < k.val + 2 := by omega
  have hcoeff : (lineBarrierPolynomial a x v l).coeff (k.val + 2) =
      a * v k ^ (k.val + 2) := by
    have hh : (C (x l) + C (v l) * X).coeff (k.val + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (affine_polynomial_degree_le _ _) hbig)
    change ((C (x l) + C (v l) * X) + C a * B).coeff (k.val + 2) = _
    rw [coeff_add, hh, zero_add, coeff_C_mul, hBcoeff]
  constructor
  · have hne : (lineBarrierPolynomial a x v l).coeff (k.val + 2) ≠ 0 := by
      rw [hcoeff]
      exact mul_ne_zero ha (pow_ne_zero _ hk)
    have h := le_natDegree_of_ne_zero hne
    omega
  · have hl : (C (x l) + C (v l) * X).natDegree ≤ n + 1 := by
      have h := affine_polynomial_degree_le (x l) (v l)
      omega
    have hsum := natDegree_add_le (C (x l) + C (v l) * X) (C a * B)
    change (lineBarrierPolynomial a x v l).natDegree ≤ n + 1
    dsimp [lineBarrierPolynomial]
    exact hsum.trans (max_le hl ((natDegree_C_mul_le _ _).trans hBdeg))

end OTConverse
