module

public import KahlerExtension.Foundations.Current.Closed
public import KahlerExtension.Foundations.Current.Energy

/-!
# Local trace bounds from the coefficients

For Lemma 5.2, integrability of the entries of the form gives
finite local trace mass without a separate potential or closedness.
-/

public section

noncomputable section

open Set MeasureTheory Topology Filter
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  {μ : Measure E} {D G : Set E} {A : E → E →L[ℂ] E}

/-- If the coefficients of `A` are locally integrable on `G`, then the trace density of `A` in every
orthonormal basis has finite mass near every point of `G` in the closure of `D`. -/
theorem HasLocalCoefficients.trace (h : HasLocalCoefficients μ D G A)
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ E) : HasLocalTraceMass μ D G b A := by
  intro x hx
  obtain ⟨V, hV, hxV, hcoeff⟩ := h x hx.1
  refine ⟨V, hV, hxV, ?_⟩
  have hq (v : E) : IntegrableOn (fun z => formValue (A z) v) (V ∩ D) μ := by
    have hh := (hcoeff v (Complex.I • v)).const_mul (1 / 2 : ℝ)
    simp only [realTwoForm_j] at hh
    have he : (fun z => (1 / 2 : ℝ) * (2 * formValue (A z) v)) =
        (fun z => formValue (A z) v) := by funext z; ring
    rw [he] at hh
    exact hh
  have hsum : IntegrableOn (fun z => ∑ j, formValue (A z) (b j)) (V ∩ D) μ := by
    exact integrable_finsetSum _ (fun j _ => hq (b j))
  have htrace : IntegrableOn (fun z => traceDensity b (formValue ∘ A) z) (V ∩ D) μ := by
    change Integrable (fun z => (2 ^ m * ((m - 1).factorial : ℝ)) * ∑ j, formValue (A z) (b j)) (μ.restrict (V ∩ D))
    exact hsum.const_mul _
  have hbound : (∫⁻ z in V ∩ D, ENNReal.ofReal (traceDensity b (formValue ∘ A) z) ∂μ) ≤
      ∫⁻ z in V ∩ D, ENNReal.ofReal ‖traceDensity b (formValue ∘ A) z‖ ∂μ := by
    apply lintegral_mono
    intro z
    exact ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (le_of_eq (Real.norm_eq_abs _).symm))
  exact lt_of_le_of_lt hbound ((hasFiniteIntegral_iff_norm _).mp htrace.2)

end KahlerExtension
