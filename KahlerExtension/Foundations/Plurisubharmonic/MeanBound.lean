module

public import KahlerExtension.Foundations.Plurisubharmonic.Deficit

/-!
# Changing the upper bound in a submean inequality

For the construction of a pole on a countable union, work with any
sufficiently large bound on each disc before reducing it to the bound
prescribed in the definition.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} {ψ : E → EReal}

/-- For `q ≤ M` and `a ≥ 0`, raising the upper bound from `M` to `M + a` increases the deficit of
`q` by `a`. -/
theorem deficit_add_const {a M : ℝ} (ha : 0 ≤ a) {q : EReal} (hq : q ≤ M) :
    (((M + a : ℝ) : EReal) - q).toENNReal =
      ((M : EReal) - q).toENNReal + ENNReal.ofReal a := by
  cases q with
  | bot => simp
  | top => simp at hq
  | coe q =>
    have hq' : q ≤ M := by exact_mod_cast hq
    simp only [← EReal.coe_sub, EReal.real_coe_toENNReal]
    rw [show M + a - q = (M - q) + a by ring]
    rw [ENNReal.ofReal_add (sub_nonneg.mpr hq')]
    exact ha

/-- Let `ψ` be upper semicontinuous on `U` without the value `+∞`. If for each closed disc in `U`
the supermean inequality for the deficit of `ψ` from `M` holds for all sufficiently large real
`M`, then `ψ` is plurisubharmonic on `U`. -/
theorem isPSHOn_of_large_bound (husc : UpperSemicontinuousOn ψ U)
    (htop : ∀ z ∈ U, ψ z < ⊤)
    (h : ∀ (x v : E) (_hd : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • v ∈ U), ∀ᶠ M : ℝ in atTop,
      (∫⁻ a : Circle, deficit M ψ (x + (a : ℂ) • v) ∂circleLaw) ≤ deficit M ψ x) : IsPSHOn ψ U := by
  refine ⟨husc, htop, ?_⟩
  intro x v hd M hM
  obtain ⟨M', hmean, hM'⟩ := ((h x v hd).and (eventually_ge_atTop M)).exists
  let a : ℝ := M' - M
  have ha : 0 ≤ a := sub_nonneg.mpr hM'
  have he : M + a = M' := by dsimp [a]; ring
  have hxM : ψ x ≤ (M : EReal) := by simpa using hM 0 (by simp)
  have hshift (z : E) (hz : ψ z ≤ (M : EReal)) :
      deficit M' ψ z = deficit M ψ z + ENNReal.ofReal a := by
    unfold deficit
    rw [← he]
    exact deficit_add_const ha hz
  have hcirc : (fun b : Circle => deficit M' ψ (x + (b : ℂ) • v)) =
      (fun b : Circle => deficit M ψ (x + (b : ℂ) • v) + ENNReal.ofReal a) := by
    funext b
    exact hshift _ (hM b (by simp))
  rw [hcirc, lintegral_add_right _ measurable_const, hshift x hxM] at hmean
  simp only [lintegral_const, measure_univ, mul_one] at hmean
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hmean

end KahlerExtension
