module

public import KahlerExtension.Foundations.Levi.LeviChain
public import KahlerExtension.Foundations.Levi.LeviNorm

/-!
# Trace of the Levi form of a radial function

In the direct proof of the mass estimate for Lemma 7.1, the trace
of a test on the section needs a sign away from one interior ball.
-/

public section

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff InnerProductSpace

namespace KahlerExtension

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {m : ℕ} {f : ℝ → ℝ}

/-- For a C² function f of one real variable and an orthonormal basis (b_j) of a space of
dimension m, the sum over j of the Levi forms of f(|·|²) at z in the directions b_j is m f'(|z|²)
+ |z|² f''(|z|²). -/
theorem radial_levi_trace (b : OrthonormalBasis (Fin m) ℂ S)
    (hf : ContDiff ℝ 2 f) (z : S) :
    (∑ j, leviValue (fun y : S => f (‖y‖ ^ 2)) z (b j)) =
      (m : ℝ) * deriv f (‖z‖ ^ 2) + ‖z‖ ^ 2 * deriv (deriv f) (‖z‖ ^ 2) := by
  let : InnerProductSpace ℝ S := InnerProductSpace.rclikeToReal ℂ S
  let q : S → ℝ := fun y => ‖y‖ ^ 2
  have hq : ContDiff ℝ 2 q := by
    dsimp [q]
    exact contDiff_id.norm_sq ℂ
  have hqlev (v : S) : leviValue q z v = ‖v‖ ^ 2 := by
    simpa [q] using leviValue_norm_sub_sq (0 : S) z v
  have hqder (v : S) : fderiv ℝ q z v = 2 * (inner ℂ z v).re := by
    change fderiv ℝ q z v = 2 * RCLike.re (inner ℂ z v)
    rw [← real_inner_eq_re_inner (𝕜 := ℂ)]
    simp [q, innerSL_apply_apply]
  have hsq (v : S) :
      (fderiv ℝ q z v) ^ 2 + (fderiv ℝ q z (Complex.I • v)) ^ 2 =
        4 * ‖inner ℂ z v‖ ^ 2 := by
    rw [hqder, hqder]
    simp [inner_smul_right, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hterm (v : S) : leviValue (fun y : S => f (‖y‖ ^ 2)) z v =
      deriv f (‖z‖ ^ 2) * ‖v‖ ^ 2 +
        deriv (deriv f) (‖z‖ ^ 2) * ‖inner ℂ z v‖ ^ 2 := by
    have hh := leviValue_comp (u := q) (z := z) hq.contDiffAt hf.contDiffAt v
    change leviValue (fun y : S => f (‖y‖ ^ 2)) z v = _ at hh
    rw [hqlev, hsq] at hh
    linarith
  simp_rw [hterm]
  simp only [b.norm_eq_one, one_pow, mul_one, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, b.sum_sq_norm_inner_left]
  ring

end KahlerExtension
