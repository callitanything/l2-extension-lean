module

public import KahlerExtension.Foundations.Obstacle.JetAverage
public import KahlerExtension.Foundations.Obstacle.KernelControl
public import KahlerExtension.Foundations.Obstacle.AveragePull
public import KahlerExtension.Foundations.Levi.LeviRules

/-!
# Levi convergence at a point of second order expansion

For Lemma 2.2 divide the bound on the fixed kernel by the
square of the dilation. Arbitrarily small remainder constants
suffice even in directions with zero limiting Levi value.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {c : ℝ} {u : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]
  {L : Set E} {x : E} {l : E →L[ℝ] ℝ} {P : E →L[ℝ] E →L[ℝ] ℝ} {k : E → ℝ}

/-- If a continuous function `u` has the second-order expansion `jetModel x c l P` at `x`, with
error `o(‖z - x‖²)`, then in each direction `v` the Levi form at `x` of the averages of `u` tends
to that of the expansion as the scale tends to zero from above. -/
theorem dilatedAverage_levi_limit (hu : Continuous u)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 x,
      |u z - jetModel x c l P z| ≤ ε * ‖z - x‖ ^ 2)
    (hk : IsAverageKernel μ 1 k) (v : E) :
    Tendsto (fun d : ℝ => leviValue (dilatedAverage μ k d u) x v)
      (𝓝[>] 0) (𝓝 (leviValue (jetModel x c l P) x v)) := by
  let J := jetModel x c l P
  let A : ℝ := ∫ z, |leviValue k (-z) v| ∂μ
  have hA : 0 ≤ A := integral_nonneg (fun _ => abs_nonneg _)
  have hJ : Continuous J := jetModel_contDiff.continuous
  have hJlev (d : ℝ) : leviValue (dilatedAverage μ k d J) x v = leviValue J x v := by
    obtain ⟨a, ha⟩ := dilatedAverage_jet hk d x c l P
    rw [ha]
    have hJs : ContDiff ℝ 2 J := jetModel_contDiff.of_le (by simp)
    have hh := leviValue_add (p := x) hJs.contDiffAt
      ((contDiff_const : ContDiff ℝ 2 (fun _ : E => a)).contDiffAt) v
    have hz : leviValue (fun _ : E => a) x v = 0 := by simp [leviValue, secondReal]
    simpa [J, hz] using hh
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε / (2 * (1 + A))
  have he0 : 0 < e := by dsimp [e]; positivity
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (he e he0)
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < δ := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with d hd hd'
    exact ⟨hd, hd'⟩
  filter_upwards [hsmall] with d ⟨hd, hdδ⟩
  have hrem (z : E) (hz : z ∈ closedBall (0 : E) 1) :
      |u (x + d • z) - J (x + d • z)| ≤ e * d ^ 2 := by
    have hn : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
    have hnorm : ‖d • z‖ ≤ d := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd]
      nlinarith [norm_nonneg z]
    have hmem : x + d • z ∈ ball x δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      linarith
    have hh := hδsub hmem
    change |u (x + d • z) - J (x + d • z)| ≤ e * ‖x + d • z - x‖ ^ 2 at hh
    have hsq : ‖x + d • z - x‖ ^ 2 ≤ d ^ 2 := by
      rw [add_sub_cancel_left]
      nlinarith [norm_nonneg (d • z)]
    exact hh.trans (mul_le_mul_of_nonneg_left hsq he0.le)
  have hbound := slide_levi_error (μ := μ) (hu.comp (by fun_prop : Continuous (fun z : E => x + d • z)))
    (hJ.comp (by fun_prop : Continuous (fun z : E => x + d • z))) hk v
    (mul_nonneg he0.le (sq_nonneg d)) hrem
  simp only [Function.comp_def] at hbound
  rw [← dilatedAverage_levi hu hk hd, ← dilatedAverage_levi hJ hk hd, hJlev] at hbound
  have hpos : 0 < d ^ 2 := sq_pos_of_pos hd
  have hbd : |leviValue (dilatedAverage μ k d u) x v - leviValue J x v| ≤ e * A := by
    have hh : d ^ 2 * |leviValue (dilatedAverage μ k d u) x v - leviValue J x v| ≤
        d ^ 2 * (e * A) := by
      rw [← mul_sub, abs_mul, abs_of_pos hpos] at hbound
      change _ ≤ e * d ^ 2 * A at hbound
      nlinarith [hbound]
    exact le_of_mul_le_mul_left hh hpos
  have heA : e * A < ε := by
    dsimp [e]
    have hden : 0 < 2 * (1 + A) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hbd heA

end KahlerExtension
