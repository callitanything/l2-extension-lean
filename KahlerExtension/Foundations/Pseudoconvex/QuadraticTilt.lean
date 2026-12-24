module

public import KahlerExtension.Foundations.Levi.LeviNorm
public import KahlerExtension.Foundations.Levi.LeviRules
public import KahlerExtension.Foundations.Pseudoconvex.Tilt

/-!
# A regular strict plurisubharmonic perturbation

The perturbation is small on a prescribed compact. Its Levi form
is positive definite wherever the original Levi form was nonnegative.
This prepares inner domains for the hyperplane case of Lemma 2.3.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {K : Set E} {u : E → ℝ} {r : ℝ}

/-- Given a smooth real function `u`, a compact set `K` and `r > 0`, there is a smooth function
`v` with `|v - u| < r` on `K` whose derivative is nonzero at each zero of `v`, and whose Levi form
is positive definite at every point where that of `u` is nonnegative. -/
theorem strict_regular_approximation (hu : ContDiff ℝ ∞ u) (hK : IsCompact K)
    (hr : 0 < r) :
    ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ (∀ x ∈ K, |v x - u x| < r) ∧
      (∀ x, v x = 0 → fderiv ℝ v x ≠ 0) ∧
      ∀ x, (∀ w, 0 ≤ leviValue u x w) → ∀ w : E, w ≠ 0 → 0 < leviValue v x w := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_norm.continuousOn : ContinuousOn (fun x : E => ‖x‖) K)
  let Q : ℝ := max B 0
  have hQ : 0 ≤ Q := le_max_right _ _
  have hnorm (x : E) (hx : x ∈ K) : ‖x‖ ≤ Q := by
    have hh := hB x hx
    have h1 : ‖x‖ ≤ B := by simpa using hh
    exact h1.trans (le_max_left _ _)
  let δ : ℝ := r / (4 * (1 + Q + Q ^ 2))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hbudget : δ * (1 + Q + Q ^ 2) < r := by
    dsimp [δ]
    have hd : 0 < 4 * (1 + Q + Q ^ 2) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
    nlinarith
  let f : E → ℝ := fun x => u x + δ * ‖x - (0 : E)‖ ^ 2
  have hquad : ContDiff ℝ ∞ (fun x : E => ‖x - (0 : E)‖ ^ 2) := (contDiff_id.sub contDiff_const).norm_sq ℂ
  have hf : ContDiff ℝ ∞ f := hu.add (contDiff_const.mul hquad)
  obtain ⟨l, t, hl, ht, hreg⟩ := exists_regular_tilt (hf.of_le (by simp)) 0 hδ
  let v : E → ℝ := fun x => f x - l x - t
  have hv : ContDiff ℝ ∞ v := (hf.sub l.contDiff).sub contDiff_const
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · intro x hx
    have hlx : |l x| ≤ δ * Q := by
      have hh := l.le_opNorm x
      have hh' : ‖l x‖ ≤ δ * Q := by
        calc
          _ ≤ ‖l‖ * ‖x‖ := hh
          _ ≤ δ * Q := mul_le_mul hl.le (hnorm x hx) (norm_nonneg _) hδ.le
      simpa [Real.norm_eq_abs] using hh'
    have hx2 : ‖x‖ ^ 2 ≤ Q ^ 2 := (sq_le_sq₀ (norm_nonneg x) hQ).2 (hnorm x hx)
    have hquad' : δ * ‖x‖ ^ 2 ≤ δ * Q ^ 2 := mul_le_mul_of_nonneg_left hx2 hδ.le
    have ht' : |t| < δ := by simpa using ht
    dsimp [v, f]
    simp only [sub_zero]
    rw [abs_lt]
    have hlx' := abs_le.mp hlx
    have ht'' := abs_lt.mp ht'
    have hnon : 0 ≤ δ * ‖x‖ ^ 2 := mul_nonneg hδ.le (sq_nonneg _)
    constructor <;> nlinarith
  · intro x hx hz
    have hfx : f x - l x = t := by dsimp [v] at hx; linarith
    apply hreg x hfx
    have hd : fderiv ℝ v x = fderiv ℝ f x - l := by
      change fderiv ℝ (f - (l : E → ℝ) - fun _ => t) x = _
      rw [fderiv_sub ((hf.differentiable (by simp) x).sub l.differentiableAt) (differentiableAt_const t),
        fderiv_sub (hf.differentiable (by simp) x) l.differentiableAt]
      simp
    rw [hd] at hz
    exact sub_eq_zero.mp hz
  · intro x hnon w hw
    have hlinear : leviValue (fun z : E => -l z - t) x w = 0 := by
      have he : fderiv ℝ (fun z : E => -l z - t) = fun _ => -l := by
        funext z
        change fderiv ℝ (-(l : E → ℝ) - fun _ => t) z = _
        rw [fderiv_sub l.differentiableAt.neg (differentiableAt_const t)]
        simp
      simp [leviValue, secondReal, he]
    have hlin : ContDiff ℝ 2 (fun z : E => -l z - t) := l.contDiff.neg.sub contDiff_const
    have hsum := leviValue_add (p := x) (hf.of_le (by simp)).contDiffAt hlin.contDiffAt w
    have hflev := leviValue_add (p := x) (v := fun z : E => δ * ‖z - (0 : E)‖ ^ 2) (hu.of_le (by simp)).contDiffAt
      ((contDiff_const.mul (hquad.of_le (by simp))).contDiffAt) w
    have hqlev := leviValue_const_mul (p := x) δ (hquad.of_le (by simp)).contDiffAt w
    have hvlev : leviValue v x w = leviValue u x w + δ * ‖w‖ ^ 2 := by
      change leviValue (fun z : E => f z - l z - t) x w = _
      have heq : (fun z : E => f z - l z - t) = (fun z : E => f z + (-l z - t)) := by
        funext z; ring
      rw [heq, hsum, hlinear, add_zero, hflev, hqlev, leviValue_norm_sub_sq]
    rw [hvlev]
    exact add_pos_of_nonneg_of_pos (hnon w) (mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hw)))

end KahlerExtension
