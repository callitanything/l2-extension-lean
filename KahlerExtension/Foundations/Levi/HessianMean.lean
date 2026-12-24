module

public import KahlerExtension.Foundations.Plurisubharmonic.Circle
public import KahlerExtension.Foundations.Levi.Levi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The first two moments in a complex line

The normalized measure is invariant under multiplication by minus one
and by i. These two symmetries give the linear and quadratic averages
for the trace-mass argument of Lemma 7.1.
-/

public section

noncomputable section

open Set MeasureTheory Complex

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A real linear functional has mean zero on the circle of vectors `aw`, |a| = 1. -/
theorem circle_linear_integral (L : E →L[ℝ] ℝ) (w : E) :
    (∫ a : Circle, L ((a : ℂ) • w) ∂circleLaw) = 0 := by
  have h := circleLaw_integral_neg (fun a : Circle => L ((a : ℂ) • w))
  have hneg : (fun a : Circle => L (((-a : Circle) : ℂ) • w)) =
      (fun a : Circle => -L ((a : ℂ) • w)) := by
    funext a
    simp
  rw [hneg, integral_neg] at h
  linarith

/-- The mean over the circle of vectors `aw`, |a| = 1, of half the real second derivative of f in
the direction `aw` is the Levi form of f in the direction `w`. -/
theorem circle_second_integral (f : E → ℝ) (x w : E) :
    (∫ a : Circle, secondReal f x ((a : ℂ) • w) / 2 ∂circleLaw) =
      leviValue f x w := by
  let H := fderiv ℝ (fderiv ℝ f) x
  let q : Circle → ℝ := fun a => secondReal f x ((a : ℂ) • w) / 2
  let i : Circle := ⟨I, by simp [Submonoid.unitSphere, Complex.norm_I]⟩
  have hrot : (∫ a, q (i * a) ∂circleLaw) = ∫ a, q a ∂circleLaw := circleLaw_integral_mul q i
  have hq : Integrable q circleLaw := by
    apply Continuous.integrable_of_hasCompactSupport
    · dsimp [q, secondReal]
      fun_prop
    · exact HasCompactSupport.of_compactSpace _
  have hqi : Integrable (fun a => q (i * a)) circleLaw := by
    exact (circleLaw_mul i).integrable_comp_of_integrable hq
  have hpair (a : Circle) : q a + q (i * a) = 2 * leviValue f x w := by
    have h := real_pair_rotate H w (a : ℂ)
    have hn : Complex.normSq (a : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq]
      simp
    rw [hn, one_mul] at h
    have hi : ((i * a : Circle) : ℂ) = I * (a : ℂ) := rfl
    change secondReal f x ((a : ℂ) • w) / 2 +
      secondReal f x (((i * a : Circle) : ℂ) • w) / 2 = 2 * leviValue f x w
    rw [hi, mul_smul]
    change H ((a : ℂ) • w) ((a : ℂ) • w) / 2 +
      H (I • ((a : ℂ) • w)) (I • ((a : ℂ) • w)) / 2 =
        2 * ((H w w + H (I • w) (I • w)) / 4)
    linarith
  have hs : (∫ a, q a + q (i * a) ∂circleLaw) = 2 * leviValue f x w := by
    simp_rw [hpair]
    simp
  rw [integral_add hq hqi, hrot] at hs
  dsimp [q] at hs
  linarith

/-- The Levi form scales by t² when the direction is multiplied by the real number `t`. -/
theorem leviValue_real_smul (f : E → ℝ) (x v : E) (t : ℝ) :
    leviValue f x (t • v) = t ^ 2 * leviValue f x v := by
  have h := leviValue_smul f x v (t : ℂ)
  simpa [Complex.coe_smul, Complex.normSq_ofReal, pow_two] using h

end KahlerExtension
