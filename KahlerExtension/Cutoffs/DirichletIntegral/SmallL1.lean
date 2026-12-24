module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The first absolute moment of a small derivative

On the finite measure set used in Lemma 3.4(b), the square
integral controls the first absolute moment.
-/

public section

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- On a finite measure space, if fₙ and fₙ² are integrable and the integrals of fₙ² tend to
zero, then the integrals of |fₙ| tend to zero. -/
theorem tendsto_abs_of_sq_integral [IsFiniteMeasure μ] {f : ℕ → X → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (h2 : ∀ n, Integrable (fun z => (f n z) ^ 2) μ)
    (ht : Tendsto (fun n => ∫ z, (f n z) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, |f n z| ∂μ) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards with n
    have hh : 0 ≤ ∫ z, |f n z| ∂μ := integral_nonneg (fun z => abs_nonneg _)
    linarith
  · intro b hb
    let V : ℝ := μ.real univ
    have hV : 0 ≤ V := measureReal_nonneg
    let e : ℝ := b / (2 * (V + 1))
    have he : 0 < e := div_pos hb (by positivity)
    have heV : e * V < b := by
      have hh : e * (2 * (V + 1)) = b := by
        dsimp [e]
        exact div_mul_cancel₀ b (by positivity)
      nlinarith
    have hlim : Tendsto (fun n => e * V + e⁻¹ * ∫ z, (f n z) ^ 2 ∂μ)
        atTop (𝓝 (e * V)) := by
      simpa using tendsto_const_nhds.add (ht.const_mul e⁻¹)
    filter_upwards [hlim.eventually (eventually_lt_nhds heV)] with n hn
    have hpoint (z : X) : |f n z| ≤ e + e⁻¹ * (f n z) ^ 2 := by
      have hi : 0 ≤ e⁻¹ := inv_nonneg.mpr he.le
      by_cases hx : |f n z| ≤ e
      · exact hx.trans (le_add_of_nonneg_right (mul_nonneg hi (sq_nonneg _)))
      · have hh : e * |f n z| ≤ |f n z| * |f n z| :=
          mul_le_mul_of_nonneg_right (le_of_not_ge hx) (abs_nonneg _)
        have hh' := mul_le_mul_of_nonneg_left hh hi
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt he), one_mul, ← pow_two, sq_abs] at hh'
        linarith
    have hupper : (∫ z, |f n z| ∂μ) ≤
        ∫ z, e + e⁻¹ * (f n z) ^ 2 ∂μ :=
      integral_mono (hf n).abs ((integrable_const e).add ((h2 n).const_mul e⁻¹)) hpoint
    have heq : (∫ z, e + e⁻¹ * (f n z) ^ 2 ∂μ) =
        e * V + e⁻¹ * ∫ z, (f n z) ^ 2 ∂μ := by
      rw [integral_add (integrable_const e) ((h2 n).const_mul e⁻¹), integral_const_mul]
      simp [integral_const, V, mul_comm]
    rw [heq] at hupper
    exact lt_of_le_of_lt hupper hn

end KahlerExtension
