module

public import KahlerExtension.Foundations.Current.TestValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Integrability of a localized exterior derivative test

The coefficients in Lemma 6.2 are only assumed integrable on the
intersection of the original set with the testing neighborhood.
-/

public section

noncomputable section

open Set MeasureTheory Topology Filter
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  {μ : Measure E} {D U : Set E} {A : E → E →L[ℂ] E} [BorelSpace E] {f : E → ℝ}

/-- If the coefficients of `A` are integrable on `U` ∩ `D` and f is continuously differentiable with
compact support in `U`, then the integrand of the closedness test is integrable on `D`. -/
theorem cyclicValue_integrable (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (ht : tsupport f ⊆ U)
    (hi : ∀ v w : E, IntegrableOn (fun z => realTwoForm (A z) v w) (U ∩ D) μ)
    (a b c : E) :
    IntegrableOn (fun z => cyclicValue (fderiv ℝ f z) (A z) a b c) D μ := by
  have hcont (v : E) : Continuous (fun z => fderiv ℝ f z v) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hterm (v w t : E) :
      IntegrableOn (fun z => fderiv ℝ f z v * realTwoForm (A z) w t) D μ := by
    obtain ⟨C, hC⟩ := (hcont v).bounded_above_of_compact_support (hc.fderiv_apply ℝ v)
    have hiK : IntegrableOn (fun z => realTwoForm (A z) w t) (tsupport f ∩ D) μ :=
      (hi w t).mono_set (inter_subset_inter_left D ht)
    have hp := hiK.bdd_mul (hcont v).aestronglyMeasurable (Filter.Eventually.of_forall hC)
    have hpK : IntegrableOn (fun z => fderiv ℝ f z v * realTwoForm (A z) w t)
        (tsupport f) (μ.restrict D) := by
      simpa only [IntegrableOn, Measure.restrict_restrict hc.measurableSet] using hp
    apply hpK.integrable_of_forall_notMem_eq_zero
    intro z hz
    simp [fderiv_of_notMem_tsupport ℝ hz]
  convert ((hterm a b c).add (hterm b c a)).add (hterm c a b) using 1
  ext z
  rfl

end KahlerExtension
