module

public import KahlerExtension.Foundations.MongeAmpere.SmoothCapacity

/-!
# A common scale for comparison

All levels in Proposition 4.1 can use one upper bound on the
scaled potential. Once the lower bound is known, the error and
the cutoff index can be chosen independently.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {p : E}
  {r : ℝ} {q : E → ℝ}

/-- For q continuous on the closed ball there is δ > 0 with δ q ≤ 1/4 on the open ball. -/
theorem exists_comparison_scale (hq : ContinuousOn q (closedBall p r)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ ball p r, δ * q z ≤ 1 / 4 := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn hq
  have hpos : 0 < 4 * (|M| + 1) := by positivity
  refine ⟨(4 * (|M| + 1))⁻¹, inv_pos.mpr hpos, ?_⟩
  intro z hz
  have hzq : q z ≤ |M| + 1 := by
    have hb := hM z (ball_subset_closedBall hz)
    simp only [Real.norm_eq_abs] at hb
    linarith [le_abs_self (q z), le_abs_self M]
  rw [inv_mul_eq_div, div_le_iff₀ hpos]
  nlinarith [abs_nonneg M]

/-- For real C and positive t, δ, d there is ε > 0 such that 2 (2⁻ⁿ C) + ε < (δ t / 2)⁵ d for all
large n. -/
theorem eventually_below_mass {C t δ d : ℝ}
    (ht : 0 < t) (hδ : 0 < δ) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n : ℕ in atTop, 2 * (((2 : ℝ) ^ n)⁻¹ * C) + ε < (δ * (t / 2)) ^ 5 * d := by
  let B : ℝ := (δ * (t / 2)) ^ 5 * d
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B / 2, by positivity, ?_⟩
  have hpow : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hlim : Tendsto (fun n : ℕ => 2 * (((2 : ℝ) ^ n)⁻¹ * C)) atTop (𝓝 0) := by
    simpa using (hpow.mul_const C).const_mul 2
  have hev : ∀ᶠ n : ℕ in atTop, 2 * (((2 : ℝ) ^ n)⁻¹ * C) < B / 2 :=
    hlim.eventually_lt_const (by positivity)
  filter_upwards [hev] with n hn
  change 2 * (((2 : ℝ) ^ n)⁻¹ * C) + B / 2 < B
  linarith

end KahlerExtension
