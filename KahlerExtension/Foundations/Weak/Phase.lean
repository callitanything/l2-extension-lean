module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# From a real directional estimate to the Hermitian estimate

Lemma 3.1(a) of the manuscript. The real differential is L and the Hermitian
form is represented by its quadratic function q. The squared speed in the
Riemannian metric is 2 q. The phase argument recovers the factor 1/2 without
losing a factor of two by separately estimating two real derivatives.
-/

@[expose] public section

noncomputable section

open Complex

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The complex-linear part of a real-valued differential at a vector. -/
def dzPart (L : E →L[ℝ] ℝ) (v : E) : ℂ :=
  ((L v : ℂ) - I * (L (I • v) : ℂ)) / 2

/-- The squared modulus of `dzPart L v` is one quarter of `(L v)² + (L (i v))²`. -/
theorem normSq_dzPart (L : E →L[ℝ] ℝ) (v : E) :
    Complex.normSq (dzPart L v) = ((L v) ^ 2 + (L (I • v)) ^ 2) / 4 := by
  simp [dzPart, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  ring

/-- Let `q` satisfy `q (a v) = |a|² q v` for complex `a`, and let the real functional `L` satisfy
`(L v)² ≤ 2 R⁻² q v` for all `v`. Then the sum `(L v)² + (L (i v))²` satisfies the same bound
`2 R⁻² q v`. -/
theorem phase_bound {L : E →L[ℝ] ℝ} {q : E → ℝ} {R : ℝ}
    (hq : ∀ (a : ℂ) (v : E), q (a • v) = Complex.normSq a * q v)
    (hL : ∀ v, (L v) ^ 2 ≤ 2 * (R⁻¹) ^ 2 * q v) (v : E) :
    (L v) ^ 2 + (L (I • v)) ^ 2 ≤ 2 * (R⁻¹) ^ 2 * q v := by
  let x := L v
  let y := L (I • v)
  let a : ℂ := (x : ℂ) + (y : ℂ) * I
  have ha : a • v = x • v + y • (I • v) := by
    simp [a, add_smul, ← Complex.real_smul]
  have hreal : L (a • v) = x ^ 2 + y ^ 2 := by
    rw [ha, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    dsimp [x, y]
    ring
  have hnorm : Complex.normSq a = x ^ 2 + y ^ 2 := by
    simp [a, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have hb := hL (a • v)
  rw [hreal, hq, hnorm] at hb
  have hn : 0 ≤ x ^ 2 + y ^ 2 := add_nonneg (sq_nonneg x) (sq_nonneg y)
  by_cases hz : x ^ 2 + y ^ 2 = 0
  · dsimp [x, y] at hz
    rw [hz]
    have := hL v
    nlinarith [sq_nonneg (L v)]
  · have hp : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne hn (Ne.symm hz)
    dsimp [x, y] at hp hb ⊢
    nlinarith

/-- Let `q` satisfy `q (a v) = |a|² q v` for complex `a`, and let the real functional `L` satisfy
`(L v)² ≤ 2 R⁻² q v` for all `v`. Then the squared modulus of the complex-linear part `dzPart L v`
is at most `(1/2) R⁻² q v`. -/
theorem normSq_dzPart_le {L : E →L[ℝ] ℝ} {q : E → ℝ} {R : ℝ}
    (hq : ∀ (a : ℂ) (v : E), q (a • v) = Complex.normSq a * q v)
    (hL : ∀ v, (L v) ^ 2 ≤ 2 * (R⁻¹) ^ 2 * q v) (v : E) :
    Complex.normSq (dzPart L v) ≤ (1 / 2 : ℝ) * (R⁻¹) ^ 2 * q v := by
  rw [normSq_dzPart]
  have h := phase_bound hq hL v
  linarith

end KahlerExtension
