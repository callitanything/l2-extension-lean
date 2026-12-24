module

public import KahlerExtension.Foundations.Potentials.PrescribedLevi
public import KahlerExtension.Foundations.Current.Energy

/-!
# From integrability in every direction to trace mass

The density of Lemma 3.1(b) is a positive multiple of a finite sum.
For the restriction in Lemma 7.1 a bound on its positive part suffices.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {m : ℕ} {U : Set E} {q : E → E → ℝ}

/-- If for every vector v the function q(·, v) is continuous on the measurable set `U` and its
positive part has finite integral there, then the positive part of the trace density of q along
finitely many vectors has finite integral over `U`. -/
theorem traceDensity_lintegral_lt_top (b : Fin m → E)
    (hU : MeasurableSet U) (hc : ∀ v, ContinuousOn (fun z => q z v) U)
    (hm : ∀ v : E, (∫⁻ z in U, ENNReal.ofReal (q z v) ∂μ) < ∞) :
    (∫⁻ z in U, ENNReal.ofReal (traceDensity b q z) ∂μ) < ∞ := by
  let c : ℝ := 2 ^ m * ((m - 1).factorial : ℝ)
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hsum (z : E) (s : Finset (Fin m)) :
      ENNReal.ofReal (∑ j ∈ s, q z (b j)) ≤ ∑ j ∈ s, ENNReal.ofReal (q z (b j)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ENNReal.ofReal_add_le.trans (add_le_add_right ih _)
  have hmeas (j : Fin m) : AEMeasurable (fun z => ENNReal.ofReal (q z (b j))) (μ.restrict U) :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((hc (b j)).aestronglyMeasurable hU).aemeasurable
  have hfinite : (∫⁻ z in U, ∑ j, ENNReal.ofReal (q z (b j)) ∂μ) < ∞ := by
    rw [lintegral_finsetSum' Finset.univ (fun j _ => hmeas j)]
    exact ENNReal.sum_lt_top.mpr (fun j _ => hm (b j))
  have hbound : (∫⁻ z in U, ENNReal.ofReal (traceDensity b q z) ∂μ) ≤
      ENNReal.ofReal c * ∫⁻ z in U, ∑ j, ENNReal.ofReal (q z (b j)) ∂μ := by
    rw [← lintegral_const_mul' _ _ (by simp)]
    apply lintegral_mono
    intro z
    change ENNReal.ofReal (c * ∑ j, q z (b j)) ≤ _
    rw [ENNReal.ofReal_mul hc0]
    change ENNReal.ofReal c * ENNReal.ofReal (∑ j, q z (b j)) ≤
      ENNReal.ofReal c * ∑ j, ENNReal.ofReal (q z (b j))
    gcongr
    exact hsum z Finset.univ
  exact lt_of_le_of_lt hbound (ENNReal.mul_lt_top (by simp) hfinite)

end KahlerExtension
