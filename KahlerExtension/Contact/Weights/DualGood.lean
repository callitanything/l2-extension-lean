module

public import KahlerExtension.Foundations.Plane.GoodSet

/-!
# Directional tests with an exceptional set

For the dual form of the energy estimate in Lemma 6.3, a local
bound controls the part outside the good set. The final constant
does not depend on this local bound.
-/

public section

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {S W : Set X} {d g y : X → ℝ} {C B : ℝ}

/-- Let |y| ≤ |d| on `S`. If the integral of d² is at most C over `S ∩ W` and at most B over `S`,
and the integral of g² over `S \ W` is at most 1 / (B + 1), then the integral of y g over `S` has
absolute value at most C + 2 plus the integral of g² over `S`. The bound does not involve B. -/
theorem dual_bound_of_good_set (hW : MeasurableSet W)
    (hd : IntegrableOn (fun z => d z ^ 2) S μ)
    (hg : IntegrableOn (fun z => g z ^ 2) S μ)
    (hy : IntegrableOn (fun z => y z * g z) S μ)
    (hyp : ∀ z ∈ S, |y z| ≤ |d z|)
    (hc : (∫ z in S ∩ W, d z ^ 2 ∂μ) ≤ C)
    (hb : (∫ z in S, d z ^ 2 ∂μ) ≤ B)
    (hex : (∫ z in S \ W, g z ^ 2 ∂μ) ≤ (B + 1)⁻¹) :
    |∫ z in S, y z * g z ∂μ| ≤ C + 2 + ∫ z in S, g z ^ 2 ∂μ := by
  let ν := μ.restrict S
  let d2 : X → ℝ := fun z => d z ^ 2
  let g2 : X → ℝ := fun z => g z ^ 2
  let q : X → ℝ := fun z => y z * g z
  have hB0 : 0 ≤ B := by
    have hi : 0 ≤ ∫ z in S, d z ^ 2 ∂μ := integral_nonneg (fun z => sq_nonneg _)
    linarith
  have hBp : 0 < B + 1 := by linarith
  have hpairs (z : X) (hz : z ∈ S) : |q z| ≤ |d z| * |g z| := by
    dsimp [q]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hyp z hz) (abs_nonneg _)
  have hpoint (α β : ℝ) (hh : ∀ z ∈ S, |q z| ≤ α * d2 z + β * g2 z) :
      ∀ᵐ z ∂ν, |q z| ≤ α * d2 z + β * g2 z := by
    have hm : NullMeasurableSet {z | |q z| ≤ α * d2 z + β * g2 z} ν :=
      hy.abs.aestronglyMeasurable.nullMeasurableSet_le
        ((hd.const_mul α).aestronglyMeasurable.add (hg.const_mul β).aestronglyMeasurable)
    exact (ae_restrict_iff₀ hm).2 (Filter.Eventually.of_forall hh)
  have hgood : ∀ᵐ z ∂ν, |q z| ≤ d2 z + g2 z := by
    have hh := hpoint 1 1 (by
      intro z hz
      have hmul := hpairs z hz
      dsimp [d2, g2]
      nlinarith [sq_nonneg (|d z| - |g z|), sq_abs (d z), sq_abs (g z)])
    simpa using hh
  have hbad : ∀ᵐ z ∂ν, |q z| ≤ (B + 1)⁻¹ * d2 z + (B + 1) * g2 z := by
    apply hpoint
    intro z hz
    have hmul := hpairs z hz
    have hsq := sq_nonneg (|d z| - (B + 1) * |g z|)
    have hnum : |q z| * (B + 1) ≤ d z ^ 2 + (B + 1) ^ 2 * g z ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hmul hBp.le
      nlinarith [sq_abs (d z), sq_abs (g z)]
    have hdiv := (le_div_iff₀ hBp).2 hnum
    dsimp [d2, g2]
    calc
      |q z| ≤ (d z ^ 2 + (B + 1) ^ 2 * g z ^ 2) / (B + 1) := hdiv
      _ = (B + 1)⁻¹ * d z ^ 2 + (B + 1) * g z ^ 2 := by field_simp
  have hdout : (∫ z in S \ W, d2 z ∂μ) ≤ B := by
    have hnon : 0 ≤ ∫ z in S ∩ W, d2 z ∂μ := integral_nonneg (fun z => sq_nonneg _)
    have he := integral_inter_add_sdiff hW hd
    change (∫ z in S ∩ W, d2 z ∂μ) + (∫ z in S \ W, d2 z ∂μ) = ∫ z in S, d2 z ∂μ at he
    linarith
  have hgout : 0 ≤ ∫ z in S \ W, g2 z ∂μ := integral_nonneg (fun z => sq_nonneg _)
  have hgin : (∫ z in S ∩ W, g2 z ∂μ) ≤ ∫ z in S, g2 z ∂μ := by
    have he := integral_inter_add_sdiff hW hg
    change (∫ z in S ∩ W, g2 z ∂μ) + (∫ z in S \ W, g2 z ∂μ) = ∫ z in S, g2 z ∂μ at he
    linarith
  have hin : (∫ z in S ∩ W, |q z| ∂μ) ≤
      (∫ z in S ∩ W, d2 z ∂μ) + ∫ z in S ∩ W, g2 z ∂μ := by
    have hh : (∫ z in W, |q z| ∂ν) ≤ ∫ z in W, (d2 z + g2 z) ∂ν :=
      integral_mono_ae (hy.abs.integrableOn) (hd.integrableOn.add hg.integrableOn)
        (ae_restrict_of_ae hgood)
    rw [integral_add hd.integrableOn hg.integrableOn] at hh
    simpa [ν, Measure.restrict_restrict hW, inter_comm] using hh
  have hout : (∫ z in S \ W, |q z| ∂μ) ≤
      (B + 1)⁻¹ * (∫ z in S \ W, d2 z ∂μ) + (B + 1) * ∫ z in S \ W, g2 z ∂μ := by
    have hh : (∫ z in Wᶜ, |q z| ∂ν) ≤
        ∫ z in Wᶜ, ((B + 1)⁻¹ * d2 z + (B + 1) * g2 z) ∂ν :=
      integral_mono_ae (hy.abs.integrableOn)
        ((hd.integrableOn.const_mul (B + 1)⁻¹).add (hg.integrableOn.const_mul (B + 1)))
        (ae_restrict_of_ae hbad)
    rw [integral_add (hd.integrableOn.const_mul (B + 1)⁻¹)
      (hg.integrableOn.const_mul (B + 1)), integral_const_mul, integral_const_mul] at hh
    simpa [ν, Measure.restrict_restrict hW.compl, sdiff_eq, inter_comm] using hh
  have hD : (B + 1)⁻¹ * (∫ z in S \ W, d2 z ∂μ) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hdout (inv_nonneg.mpr hBp.le)
    have hinv : (B + 1)⁻¹ * (B + 1) = 1 := inv_mul_cancel₀ (ne_of_gt hBp)
    nlinarith
  have hE : (B + 1) * (∫ z in S \ W, g2 z ∂μ) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hex hBp.le
    have hinv : (B + 1) * (B + 1)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hBp)
    nlinarith
  calc
    |∫ z in S, y z * g z ∂μ| ≤ ∫ z in S, |q z| ∂μ := abs_integral_le_integral_abs
    _ = (∫ z in S ∩ W, |q z| ∂μ) + ∫ z in S \ W, |q z| ∂μ :=
      (integral_inter_add_sdiff hW hy.abs).symm
    _ ≤ C + 2 + ∫ z in S, g z ^ 2 ∂μ := by
      change _ ≤ C + 2 + ∫ z in S, g2 z ∂μ
      linarith

end KahlerExtension
