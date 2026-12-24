module

public import KahlerExtension.Foundations.Levi.StrictDisc
public import KahlerExtension.Foundations.Levi.LeviNorm
public import KahlerExtension.Foundations.Levi.LeviRules

/-!
# Disc means for nonnegative Laplacian

The smooth sign test of Lemma 3.4(b) follows by adding a positive
multiple of the squared norm, then letting the coefficient go to zero.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

namespace KahlerExtension

variable {f : ℂ → ℝ}

/-- Let f be twice continuously differentiable on ℂ with nonnegative Levi form, a quarter of the
Laplacian, at every point of the open unit disc. Then f(0) is at most the mean of f over the unit
circle. -/
theorem submean_disc (hf : ContDiff ℝ 2 f)
    (hs : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ leviValue f z 1) :
    f 0 ≤ circleShift f 1 0 := by
  by_contra hnot
  have hgap : 0 < f 0 - circleShift f 1 0 := by linarith
  let ε := (f 0 - circleShift f 1 0) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let q : ℂ → ℝ := fun z => ‖z - 0‖ ^ 2
  let g : ℂ → ℝ := fun z => f z + ε * q z
  have hq : ContDiff ℝ 2 q := by
    dsimp [q]
    exact ((contDiff_id.sub contDiff_const).norm_sq ℂ)
  have hg : ContDiff ℝ 2 g := hf.add (contDiff_const.mul hq)
  have hlev (z : ℂ) (hz : ‖z‖ < 1) : 0 < leviValue g z 1 := by
    dsimp [g]
    rw [leviValue_add hf.contDiffAt (contDiffAt_const.mul hq.contDiffAt),
      leviValue_const_mul ε hq.contDiffAt]
    have hqv : leviValue q z 1 = 1 := by
      simpa [q] using leviValue_norm_sub_sq (0 : ℂ) z (1 : ℂ)
    rw [hqv]
    nlinarith [hs z hz]
  have hmean := submean_disc_of_leviValue_pos hg hlev
  have hi : Integrable (fun a : Circle => f (0 + (a : ℂ) • (1 : ℂ))) circleLaw := by
    apply (hf.continuous.comp ?_).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    fun_prop
  have hshift : circleShift g 1 0 = circleShift f 1 0 + ε := by
    unfold circleShift
    have heq : (fun a : Circle => g (0 + (a : ℂ) • (1 : ℂ))) =
        fun a : Circle => f (0 + (a : ℂ) • (1 : ℂ)) + ε := by
      funext a
      simp [g, q]
    rw [heq, integral_add hi (integrable_const ε)]
    simp
  have hg0 : g 0 = f 0 := by simp [g, q]
  rw [hg0, hshift] at hmean
  dsimp [ε] at hmean
  linarith

end KahlerExtension
