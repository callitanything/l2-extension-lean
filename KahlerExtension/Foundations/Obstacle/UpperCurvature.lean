module

public import KahlerExtension.Foundations.Obstacle.ObstacleBase
public import KahlerExtension.Foundations.Levi.Taylor

/-!
# Directional second derivative upper bound

Apply the centered inequality of Lemma 2.2 to arbitrarily
small displacements and divide by the square of the scale.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {u : E → ℝ} {C : ℝ}

/-- For a smooth function with centered second differences bounded above with constant `C`, the
second derivative evaluated twice on `v` is at most `2 C ‖v‖²` at every point. -/
theorem HasUpperDifference.second_le (hu : HasUpperDifference C u)
    (hf : ContDiff ℝ ∞ u) (x v : E) :
    secondReal u x v ≤ 2 * C * ‖v‖ ^ 2 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let η : ℝ := ε / (2 * (‖v‖ ^ 2 + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, hδ, hTaylor⟩ := taylor_second_bound (hf.of_le (by simp)).contDiffAt hη
  let d : ℝ := δ / (2 * (‖v‖ + 1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hsmall : ‖d • v‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd]
    dsimp [d]
    have hh : 0 < 2 * (‖v‖ + 1) := by positivity
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hh).2
    nlinarith [norm_nonneg v]
  have hp := hTaylor (d • v) hsmall
  have hm := hTaylor (-(d • v)) (by simpa using hsmall)
  have hdif := hu x (d • v)
  have hs : secondReal u x (d • v) = d ^ 2 * secondReal u x v := by
    simp [secondReal, smul_eq_mul]
    ring
  have hsn : secondReal u x (-(d • v)) = d ^ 2 * secondReal u x v := by
    simp [secondReal, smul_eq_mul]
    ring
  rw [hs] at hp
  rw [hsn] at hm
  have hnorm : ‖d • v‖ ^ 2 = d ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd, mul_pow]
  rw [hnorm] at hp
  simp only [norm_neg, hnorm, map_neg] at hm
  have hp' := (abs_le.mp hp).1
  have hp'' := (abs_le.mp hp).2
  have hm' := (abs_le.mp hm).1
  have hm'' := (abs_le.mp hm).2
  have hsq : 0 < d ^ 2 := sq_pos_of_pos hd
  simp only [sub_eq_add_neg, hnorm] at hdif
  have hh : secondReal u x v ≤ 2 * C * ‖v‖ ^ 2 + 2 * η * ‖v‖ ^ 2 := by
    by_contra hn
    have hn' : 0 < secondReal u x v - (2 * C * ‖v‖ ^ 2 + 2 * η * ‖v‖ ^ 2) := by linarith
    have hmpos := mul_pos hsq hn'
    nlinarith
  have hηbound : 2 * η * ‖v‖ ^ 2 ≤ ε := by
    dsimp [η]
    have hn : 0 < ‖v‖ ^ 2 + 1 := by positivity
    have he : 2 * (ε / (2 * (‖v‖ ^ 2 + 1))) * ‖v‖ ^ 2 =
        ε * ‖v‖ ^ 2 / (‖v‖ ^ 2 + 1) := by field_simp
    rw [he]
    apply (div_le_iff₀ hn).2
    nlinarith
  linarith

end KahlerExtension
