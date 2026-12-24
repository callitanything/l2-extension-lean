module

public import KahlerExtension.Cutoffs.Metric.Length
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A model for the length convention of Lemma 3.1

On the entire Hilbert space the operator one half times the identity
gives the Euclidean distance. This tests the factor two in the speed
and supplies an instance of the path-infimum hypothesis.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The constant operator field equal to one half times the identity. -/
def flatForm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    E → E →L[ℂ] E := fun _ => (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℂ E

/-- Twice the quadratic form of `flatForm` is the squared norm. -/
theorem flatForm_value (x v : E) : 2 * formValue (flatForm E x) v = ‖v‖ ^ 2 := by
  change 2 * (inner ℂ v ((2 : ℝ)⁻¹ • v)).re = ‖v‖ ^ 2
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [Complex.mul_re, ← Complex.ofReal_pow]

/-- If E is complete, its norm distance is the path distance of `flatForm` for the identity
embedding. -/
theorem isFormDistance_flat [CompleteSpace E] : IsFormDistance (id : E → E) (flatForm E) := by
  intro x y
  refine ⟨?_, ?_⟩
  · intro L hL
    obtain ⟨a, b, γ, w, hab, hga, hgb, hγ, hw, hder, rfl⟩ := hL
    have hwint : IntervalIntegrable w volume a b := by
      apply ContinuousOn.intervalIntegrable
      simpa [uIcc_of_le hab] using hw
    have hFTC : (∫ t in a..b, w t) = γ b - γ a := by
      apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hγ _ hwint
      intro t ht
      have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
      have hd := hder t ht'
      change HasDerivWithinAt γ (w t) (Icc a b) t at hd
      exact (hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
    calc
      dist x y = ‖γ b - γ a‖ := by rw [hga, hgb, dist_eq_norm, norm_sub_rev]
      _ = ‖∫ t in a..b, w t‖ := by rw [hFTC]
      _ ≤ ∫ t in a..b, ‖w t‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ t in a..b, Real.sqrt (2 * formValue (flatForm E (id (γ t))) (w t)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        change ‖w t‖ = Real.sqrt (2 * formValue (flatForm E (γ t)) (w t))
        rw [flatForm_value, Real.sqrt_sq (norm_nonneg _)]
  · intro L hL
    apply hL
    refine ⟨0, 1, (fun t : ℝ => x + t • (y - x)), (fun _ => y - x), by norm_num, ?_, ?_, ?_, continuousOn_const, ?_, ?_⟩
    · simp
    · simp
    · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    · intro t ht
      have h : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
        convert (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const (y - x)) using 1 <;> simp
        ext s
        rfl
      simpa using h.hasDerivWithinAt
    · simp [flatForm_value, Real.sqrt_sq, dist_eq_norm, norm_sub_rev]

end KahlerExtension
