module

public import KahlerExtension.Foundations.Levi.StrictLocal
public import KahlerExtension.Foundations.Plurisubharmonic.DeficitMean
public import KahlerExtension.Foundations.Plurisubharmonic.DiscLocal
public import KahlerExtension.Foundations.Plurisubharmonic.DeficitLsc

/-!
# Submean for positive Laplacian

For Lemma 3.4(b) the local submean inequalities given by a positive Laplacian yield the submean
inequality on the whole unit disc.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

namespace KahlerExtension

variable {f : ℂ → ℝ}

/-- Let f be twice continuously differentiable on ℂ with positive Levi form at every point of the
open unit disc. Then f(0) is at most the mean of f over the unit circle. The hypothesis is
strict, the conclusion is not. For a nonnegative Levi form see `submean_disc`. -/
theorem submean_disc_of_leviValue_pos (hf : ContDiff ℝ 2 f)
    (hs : ∀ z : ℂ, ‖z‖ < 1 → 0 < leviValue f z 1) :
    f 0 ≤ circleShift f 1 0 := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuous.continuousOn
  have hM' (z : ℂ) (hz : ‖z‖ ≤ 1) : f z ≤ M := by
    have hh := hM z (mem_closedBall_zero_iff.mpr hz)
    exact (le_abs_self (f z)).trans (by simpa [Real.norm_eq_abs] using hh)
  let w : ℂ → ℝ≥0∞ := deficit M (fun z => (f z : EReal))
  have huc : UpperSemicontinuousOn (fun z => (f z : EReal)) univ :=
    (continuous_coe_real_ereal.comp hf.continuous).upperSemicontinuous.upperSemicontinuousOn _
  have hw : LowerSemicontinuous w := by
    have hh := lowerSemicontinuous_localDeficit isOpen_univ huc M
    simpa [w, localDeficit] using hh
  have hlocal : ∀ z : ℂ, ‖z‖ < 1 → ∀ᶠ p : ℂ × ℂ in 𝓝 (z, 0),
      (∫⁻ a : Circle, w (p.1 + (a : ℂ) * p.2) ∂circleLaw) ≤ w p.1 := by
    intro z hz
    have hsmall : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, 0), ‖p.1‖ + ‖p.2‖ < 1 := by
      have hc : Continuous (fun p : ℂ × ℂ => ‖p.1‖ + ‖p.2‖) := by fun_prop
      have hh : ‖z‖ + ‖(0 : ℂ)‖ < 1 := by simpa using hz
      exact (hc.tendsto (z, 0)).eventually (Iio_mem_nhds hh)
    filter_upwards [eventually_submean_of_leviValue_pos hf (hs z hz), hsmall] with p hp hsmall
    have hc : f p.1 ≤ M := hM' p.1 (by nlinarith [norm_nonneg p.2])
    have hcircle (a : Circle) : f (p.1 + (a : ℂ) * p.2) ≤ M := by
      apply hM'
      have ht := norm_add_le p.1 ((a : ℂ) * p.2)
      simp only [norm_mul, Circle.norm_coe, one_mul] at ht
      linarith
    exact (deficit_mean_iff hf.continuous p.2 hc hcircle).2 hp
  have hh := disc_supermean hw hlocal
  have h0 : f 0 ≤ M := hM' 0 (by simp)
  have hcircle (a : Circle) : f (0 + (a : ℂ) * 1) ≤ M := by
    apply hM'
    simp
  apply (deficit_mean_iff hf.continuous 1 h0 hcircle).1
  simpa [w] using hh

end KahlerExtension
