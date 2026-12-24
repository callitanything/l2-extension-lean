module

public import KahlerExtension.Foundations.Plurisubharmonic.AnnularMin
public import KahlerExtension.Foundations.MongeAmpere.SmoothCapacity

/-!
# Growth from the unit ball on a larger ball

For the detection criterion of Lemma 2.2, compare a smooth
test with the log radius between two spheres. The correction
makes the comparison strict away from the inner sphere.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {a : E}
  {u : E → ℝ} {p : E} {R H M α : ℝ}

/-- Let `u` be a smooth test with values in `[0, 1]` and nonnegative Levi form on
`closedBall p R`, where `R > 1`, and let `α > 0` satisfy `α log R ≥ 2`. If `u ≤ M` on the unit
ball about `p`, with `M ≥ 0`, then `u ≤ M + α log H` on `closedBall p H` for every `1 ≤ H ≤ R`. -/
theorem annular_growth (hR : 1 < R) (hα : 0 < α) (hlarge : 2 ≤ α * Real.log R)
    (hu : IsUnitLeviTest (closedBall p R) u) (hM : 0 ≤ M)
    (hb : ∀ z ∈ closedBall p 1, u z ≤ M)
    (hH : 1 ≤ H) (hHR : H ≤ R) : ∀ z ∈ closedBall p H, u z ≤ M + α * Real.log H := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let β₀ : ℝ := (R ^ 2)⁻¹
  have hβ : 0 < β₀ := by dsimp [β₀]; positivity
  have hβR : β₀ * R ^ 2 = 1 := inv_mul_cancel₀ (ne_of_gt (sq_pos_of_pos (by linarith)))
  let f : E → ℝ := fun z => α * Real.log ‖z - p‖ + β₀ * (1 - ‖z - p‖ ^ 2) - u z
  let A : Set E := closedBall p R ∩ {z | 1 ≤ ‖z - p‖}
  have hA : IsCompact A := (isCompact_closedBall p R).of_isClosed_subset
    (isClosed_closedBall.inter (isClosed_le continuous_const (continuous_id.sub continuous_const |>.norm))) inter_subset_left
  have hcont : ContinuousOn f A := by
    intro z hz
    have hnorm : 0 < ‖z - p‖ := by have hh : 1 ≤ ‖z - p‖ := hz.2; linarith
    have hz0 : z ≠ p := sub_ne_zero.mp (norm_pos_iff.mp hnorm)
    have hlog := (radial_log_levi hz0).1.continuousAt
    exact (((continuousAt_const.mul hlog).add (continuousAt_const.mul
      (continuousAt_const.sub ((continuousAt_id.sub continuousAt_const).norm.pow 2)))).sub
      hu.1.continuous.continuousAt).continuousWithinAt
  have hbar (z : E) (hz : z ∈ A) : -M ≤ f z := by
    by_contra hn
    have hn' : f z < -M := lt_of_not_ge hn
    obtain ⟨y, hy, hmin⟩ := hA.exists_isMinOn ⟨z, hz⟩ hcont
    have hymin : f y < -M := lt_of_le_of_lt (hmin hz) hn'
    have hylo : 1 ≤ ‖y - p‖ := hy.2
    have hyhi : ‖y - p‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hy.1
    have hyinner : 1 < ‖y - p‖ := by
      by_contra hn
      have heq : ‖y - p‖ = 1 := by linarith
      have hyb : y ∈ closedBall p 1 := by simp [mem_closedBall, dist_eq_norm, heq]
      have hh := hb y hyb
      dsimp [f] at hymin
      rw [heq] at hymin
      simp only [Real.log_one, mul_zero, one_pow, sub_self, mul_zero, add_zero] at hymin
      linarith
    have hyouter : ‖y - p‖ < R := by
      by_contra hn
      have heq : ‖y - p‖ = R := by linarith
      have hh := (hu.2 y hy.1).1.2
      have hq : 0 ≤ β₀ := hβ.le
      dsimp [f] at hymin
      rw [heq] at hymin
      nlinarith
    have hy0 : y ≠ p := sub_ne_zero.mp (norm_pos_iff.mp (by linarith : 0 < ‖y - p‖))
    have hnear : ∀ᶠ z in 𝓝 y, z ∈ A := by
      have hc : Continuous (fun z : E => ‖z - p‖) := (continuous_id.sub continuous_const).norm
      have hlow : ∀ᶠ z in 𝓝 y, 1 < ‖z - p‖ := hc.continuousAt.eventually (Ioi_mem_nhds hyinner)
      have hhigh : ∀ᶠ z in 𝓝 y, ‖z - p‖ < R := hc.continuousAt.eventually (Iio_mem_nhds hyouter)
      filter_upwards [hlow, hhigh] with z hz1 hz2
      exact ⟨by simpa [mem_closedBall, dist_eq_norm] using hz2.le, hz1.le⟩
    have hlocal : ∀ᶠ z in 𝓝 y, f y ≤ f z := hnear.mono (fun z hz => hmin hz)
    exact no_radial_min hβ hy0 (hu.1.of_le (by simp)) ((hu.2 y hy.1).2) α hlocal
  intro z hz
  have hzH : ‖z - p‖ ≤ H := by simpa [mem_closedBall, dist_eq_norm] using hz
  by_cases hz1 : ‖z - p‖ ≤ 1
  · have hzu : u z ≤ M := hb z (by simpa [mem_closedBall, dist_eq_norm] using hz1)
    have hlog : 0 ≤ Real.log H := Real.log_nonneg hH
    nlinarith
  · have hzlo : 1 ≤ ‖z - p‖ := le_of_lt (lt_of_not_ge hz1)
    have hzR : ‖z - p‖ ≤ R := hzH.trans hHR
    have hzA : z ∈ A := ⟨by simpa [mem_closedBall, dist_eq_norm] using hzR, hzlo⟩
    have hh := hbar z hzA
    have hlog : Real.log ‖z - p‖ ≤ Real.log H := Real.log_le_log (by linarith) hzH
    have hcorr : β₀ * (1 - ‖z - p‖ ^ 2) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos hβ.le
      nlinarith
    dsimp [f] at hh
    nlinarith

end KahlerExtension
