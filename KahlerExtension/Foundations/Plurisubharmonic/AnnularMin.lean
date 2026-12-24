module

public import KahlerExtension.Foundations.Levi.LeviMinimum
public import KahlerExtension.Foundations.Levi.RadialLog

/-!
# Excluding a minimum in a radial comparison

The strict correction to a logarithmic barrier has negative
Levi form in the radial direction. This gives the growth
estimate used in the capacity criterion of Lemma 2.2.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {u : E → ℝ} {p : E} {β₀ : ℝ}
  {x : E}

/-- Let `u` be of class `C²` with nonnegative Levi form at a point `x ≠ p`, and let `β₀ > 0`. For
every real `α` the function `α log ‖z - p‖ + β₀ (1 - ‖z - p‖²) - u z` has no local minimum at
`x`. -/
theorem no_radial_min (hβ : 0 < β₀) (hx : x ≠ p) (hu : ContDiff ℝ 2 u)
    (hp : ∀ v, 0 ≤ leviValue u x v) (α : ℝ) :
    let f := (fun z => α * Real.log ‖z - p‖ +
        β₀ * (1 - ‖z - p‖ ^ 2) - u z)
    ¬ (∀ᶠ z in 𝓝 x, f x ≤ f z) := by
  let q : E → ℝ := fun z => Real.log ‖z - p‖
  let h : E → ℝ := fun z => ‖z - p‖ ^ 2
  let f : E → ℝ := fun z => (α * q z + (-β₀) * h z) + (β₀ + (-1 : ℝ) * u z)
  have he : (fun z => α * Real.log ‖z - p‖ + β₀ * (1 - ‖z - p‖ ^ 2) - u z) = f := by
    funext z
    dsimp [f, q, h]
    ring
  change ¬ (∀ᶠ z in 𝓝 x,
    (fun z => α * Real.log ‖z - p‖ + β₀ * (1 - ‖z - p‖ ^ 2) - u z) x ≤
    (fun z => α * Real.log ‖z - p‖ + β₀ * (1 - ‖z - p‖ ^ 2) - u z) z)
  rw [he]
  intro hmin
  have hq := (radial_log_levi hx).1
  have hh : ContDiff ℝ 2 h := (contDiff_id.sub contDiff_const).norm_sq ℂ
  have hf : ContDiffAt ℝ 2 f x :=
    ((contDiffAt_const.mul hq).add (contDiffAt_const.mul hh.contDiffAt)).add
      (contDiffAt_const.add (contDiffAt_const.mul hu.contDiffAt))
  have hn := leviValue_nonneg_at_min hf hmin (x - p)
  have hv : leviValue f x (x - p) = -β₀ * ‖x - p‖ ^ 2 - leviValue u x (x - p) := by
    dsimp [f]
    rw [leviValue_add ((contDiffAt_const.mul hq).add (contDiffAt_const.mul hh.contDiffAt))
        (contDiffAt_const.add (contDiffAt_const.mul hu.contDiffAt)),
      leviValue_add (contDiffAt_const.mul hq) (contDiffAt_const.mul hh.contDiffAt),
      leviValue_add contDiffAt_const (contDiffAt_const.mul hu.contDiffAt),
      leviValue_const_mul α hq, leviValue_const_mul (-β₀) hh.contDiffAt,
      leviValue_const_mul (-1) hu.contDiffAt, leviValue_const]
    have hqz : leviValue q x (x - p) = 0 := (radial_log_levi hx).2
    have hhz : leviValue h x (x - p) = ‖x - p‖ ^ 2 := leviValue_norm_sub_sq p x (x - p)
    rw [hqz, hhz]
    ring
  rw [hv] at hn
  have hnorm : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hhpos : 0 < β₀ * ‖x - p‖ ^ 2 := mul_pos hβ (sq_pos_of_pos hnorm)
  linarith [hp (x - p)]

end KahlerExtension
