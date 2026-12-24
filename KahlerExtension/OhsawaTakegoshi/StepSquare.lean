module

public import Mathlib.Analysis.Complex.Basic

/-!
# Two scalar inequalities for decreasing the weight

Use the elementary identities behind Chen's weight-lowering argument
for Lemma 2.3. The second one rescales a correction to a fixed step.
-/

public section

noncomputable section

open scoped ComplexConjugate

namespace KahlerExtension

/-- For complex numbers with |w| ≤ 1, |F - w p|² ≤ (1 - |w|²) |F|² + |w̄ F - p|². -/
theorem lower_square (w F p : ℂ) (hw : 0 ≤ 1 - ‖w‖ ^ 2) :
    ‖F - w * p‖ ^ 2 ≤ (1 - ‖w‖ ^ 2) * ‖F‖ ^ 2 + ‖conj w * F - p‖ ^ 2 := by
  have hpos := mul_nonneg hw (sq_nonneg ‖p‖)
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] at *
  nlinarith

/-- For complex u, q and reals 0 < t ≤ a, t |u|² + a |u - t q|² ≤ t |u - a q|² + a |u|². -/
theorem scaled_correction (u q : ℂ) {t a : ℝ} (ht : 0 < t) (ha : t ≤ a) :
    t * ‖u‖ ^ 2 + a * ‖u - (t : ℂ) * q‖ ^ 2 ≤
      t * ‖u - (a : ℂ) * q‖ ^ 2 + a * ‖u‖ ^ 2 := by
  have hp := mul_nonneg (mul_nonneg ht.le (le_trans ht.le ha)) (mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg ‖q‖))
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at *
  nlinarith

end KahlerExtension
