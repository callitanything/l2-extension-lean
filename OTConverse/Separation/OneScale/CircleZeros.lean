module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.Complex.Basic

/-! # Zeros of real parts of polynomials on circles -/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace OTConverse

/-- On the unit circle, the zero set of the real part of a nonconstant complex polynomial
has at most twice the degree of the polynomial. -/
theorem polynomial_real_unit_circle_zeros (p : ℂ[X]) (hp : 0 < p.natDegree) :
    ∃ s : Finset ℂ, s.card ≤ 2 * p.natDegree ∧
      ∀ w : ℂ, ‖w‖ = 1 → (p.eval w).re = 0 → w ∈ s := by
  let d := p.natDegree
  let q : ℂ[X] := p.map (starRingEnd ℂ)
  let P : ℂ[X] := X ^ d * p + q.reverse
  have hq : q.natDegree = d := by
    apply natDegree_map_eq_of_injective
    exact star_injective
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at hp
  have hlead : P.coeff (d + d) = p.leadingCoeff := by
    have hz : q.reverse.coeff (d + d) = 0 := coeff_eq_zero_of_natDegree_lt (by
      have := q.reverse_natDegree_le
      omega)
    simp only [P, coeff_add, coeff_X_pow_mul, hz, add_zero, d, coeff_natDegree]
  have hP : P ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hlead
    exact (leadingCoeff_ne_zero.mpr hp0) hlead.symm
  have hdeg : P.natDegree ≤ 2 * d := by
    have h1 : (X ^ d * p).natDegree ≤ d + d := by
      exact (natDegree_mul_le.trans (by simp [d]))
    have h2 : q.reverse.natDegree ≤ d := q.reverse_natDegree_le.trans_eq hq
    exact (natDegree_add_le _ _).trans (by omega)
  refine ⟨P.roots.toFinset, (Multiset.toFinset_card_le _).trans
    ((card_roots' P).trans (by simpa [d] using hdeg)), ?_⟩
  intro w hw hreal
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  let : Invertible w⁻¹ := invertibleOfNonzero (inv_ne_zero hw0)
  have heval := eval₂_reverse_mul_pow (RingHom.id ℂ) w⁻¹ q
  simp only [invOf_eq_inv, inv_inv, eval₂_id] at heval
  have hqeval : q.eval w⁻¹ = (starRingEnd ℂ) (p.eval w) := by
    rw [Complex.inv_eq_conj hw, eval_map, eval₂_at_apply]
  have hsum : p.eval w + (starRingEnd ℂ) (p.eval w) = 0 := by
    rw [Complex.add_conj, hreal]
    simp
  have hzero : P.eval w = 0 := by
    simp only [P, eval_add, eval_mul, eval_pow, eval_X]
    rw [hq] at heval
    have : q.reverse.eval w = w ^ d * q.eval w⁻¹ := by
      have hnorm : w ^ d * (w⁻¹) ^ d = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
      calc
        q.reverse.eval w = (w ^ d * (w⁻¹) ^ d) * q.reverse.eval w := by rw [hnorm, one_mul]
        _ = w ^ d * (q.reverse.eval w * (w⁻¹) ^ d) := by ring
        _ = w ^ d * q.eval w⁻¹ := by rw [heval]
    rw [this, hqeval, ← mul_add, hsum, mul_zero]
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
  exact hzero

/-- The same bound holds on any nondegenerate complex circle written in affine form. -/
theorem polynomial_real_affine_circle_zeros (p : ℂ[X]) (hp : 0 < p.natDegree)
    (c a : ℂ) (ha : a ≠ 0) :
    ∃ s : Finset ℂ, s.card ≤ 2 * p.natDegree ∧
      ∀ z : ℂ, ‖z‖ = 1 → (p.eval (c + a * z)).re = 0 → c + a * z ∈ s := by
  let q : ℂ[X] := p.comp (C c + C a * X)
  have hdeg : q.natDegree = p.natDegree := by
    dsimp [q]
    rw [natDegree_comp, natDegree_C_add, natDegree_C_mul_X _ ha, mul_one]
  obtain ⟨s, hs, hz⟩ := polynomial_real_unit_circle_zeros q (by simpa [hdeg] using hp)
  refine ⟨s.image (fun z => c + a * z), ?_, ?_⟩
  · exact (Finset.card_image_le).trans (by simpa [hdeg] using hs)
  · intro z hn hr
    apply Finset.mem_image.mpr
    refine ⟨z, hz z hn ?_, rfl⟩
    simpa [q, eval_comp] using hr

end OTConverse
