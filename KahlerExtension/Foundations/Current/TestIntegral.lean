module

public import KahlerExtension.Foundations.Current.Mixed
public import KahlerExtension.Foundations.Current.TestValue

/-!
# The integrated test has mixed type

For Lemma 6.2. The integral of the closedness integrand inherits its cyclic, alternating and
mixed-type identities. No expansion in a basis of forms is needed.
-/

public section

noncomputable section

open Set MeasureTheory Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  {μ : Measure E} {D : Set E} {A : E → E →L[ℂ] E}

/-- If the integrands of the closedness test with f are integrable on `D` for all triples of
vectors, then the integrated test is a mixed test in the sense of `IsMixedTest`. -/
theorem exteriorTest_isMixed {f : E → ℝ}
    (hi : ∀ a b c : E, IntegrableOn
      (fun z => cyclicValue (fderiv ℝ f z) (A z) a b c) D μ) :
    IsMixedTest (exteriorTest μ D A f) := by
  let F : E → E → E → E → ℝ := fun a b c z => cyclicValue (fderiv ℝ f z) (A z) a b c
  have hE (a b c : E) : exteriorTest μ D A f a b c = ∫ z in D, F a b c z ∂μ := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d
    simp only [hE]
    calc
      _ = ∫ z in D, (F a c d z + F b c d z) ∂μ := by
        apply integral_congr_ae
        filter_upwards with z
        exact cyclicValue_add_left _ _ _ _ _ _
      _ = _ := integral_add (hi a c d) (hi b c d)
  · intro s a b c
    simp only [hE]
    calc
      _ = ∫ z in D, s * F a b c z ∂μ := by
        apply integral_congr_ae
        filter_upwards with z
        exact cyclicValue_smul_left _ _ _ _ _ _
      _ = _ := integral_const_mul _ _
  · intro a b c
    simp only [hE]
    calc
      _ = ∫ z in D, -F a b c z ∂μ := by
        apply integral_congr_ae
        filter_upwards with z
        exact cyclicValue_swap _ _ _ _ _
      _ = _ := integral_neg _
  · intro a b c
    simp only [hE]
    apply integral_congr_ae
    filter_upwards with z
    exact cyclicValue_rotate _ _ _ _ _
  · intro a b c
    simp only [hE]
    have h12 := integral_add (hi (Complex.I • a) (Complex.I • b) c)
      (hi (Complex.I • b) (Complex.I • c) a)
    have h123 := integral_add ((hi (Complex.I • a) (Complex.I • b) c).add
      (hi (Complex.I • b) (Complex.I • c) a)) (hi (Complex.I • c) (Complex.I • a) b)
    simp only [Pi.add_apply] at h12 h123
    rw [h12] at h123
    rw [← h123]
    apply integral_congr_ae
    filter_upwards with z
    exact cyclicValue_mixed _ _ _ _ _

end KahlerExtension
