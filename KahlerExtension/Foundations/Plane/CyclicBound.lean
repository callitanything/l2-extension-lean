module

public import KahlerExtension.Foundations.Plane.Energy

/-!
# Controlling one closedness test

Lemma 6.1(b) needs just the triples a, ia, b. The bound is valid
even when a and b are dependent and the quadratic form is singular.
-/

public section

noncomputable section

open Complex Set

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- For a nonnegative form, the square of the closedness integrand with a covector l on the triple
`a`, `ia`, `b` is at most twice `formValue T a` times the energy `planeEnergy` of l. The vectors `a`
and `b` may be dependent. -/
theorem cyclicValue_energy_sq (T : E →L[ℂ] E) (hp : ∀ x : E, 0 ≤ formValue T x)
    (a b : E) (l : E →L[ℝ] ℝ) :
    cyclicValue l T a (I • a) b ^ 2 ≤
      2 * formValue T a * planeEnergy T a b l l := by
  let P : E := planeVector a b l
  let C : ℝ := cyclicValue l T a (I • a) b
  have hc : C = -realTwoForm T P (I • a) := by
    dsimp [C, P]
    simp [cyclicValue, planeVector, realTwoForm, ← Complex.coe_smul, map_add, map_sub,
      map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.mul_re, Complex.mul_im]
    ring
  have hexp (t : ℝ) : 2 * formValue T (t • P + a) =
      (2 * formValue T P) * (t * t) +
        (2 * realTwoForm T P (I • a)) * t + 2 * formValue T a := by
    simp [formValue, realTwoForm, ← Complex.coe_smul, map_add, map_smul,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.mul_re, Complex.mul_im]
    ring
  have hpoly (t : ℝ) : 0 ≤ (planeEnergy T a b l l) * (t * t) +
      (-2 * C) * t + 2 * formValue T a := by
    have hh := mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (hp (t • P + a))
    rw [hexp] at hh
    have he : planeEnergy T a b l l = 2 * formValue T P := planeEnergy_self T a b l
    rw [he, hc]
    simpa using hh
  have hdisc := discrim_le_zero hpoly
  unfold discrim at hdisc
  dsimp [C] at hdisc
  nlinarith

end KahlerExtension
