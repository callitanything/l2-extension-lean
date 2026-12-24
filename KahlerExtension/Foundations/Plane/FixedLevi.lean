module

public import KahlerExtension.Foundations.Plane.Hessian
public import KahlerExtension.Foundations.Current.TestIntegrable

/-!
# Integrable fixed tests

The closedness argument in Lemma 6.1(b) estimates a sequence
by a fixed second derivative test on the set of finite mass.
-/

public section

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} {D N : Set E} {T : E → E →L[ℂ] E}

/-- If the coefficients of `T` are integrable on `N` ∩ `D` and f is twice continuously
differentiable with compact support in `N`, then the density `planeLevi` of f is integrable on
`D`. -/
theorem planeLevi_integrable {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ N)
    (hi : ∀ v w : E, IntegrableOn (fun z => realTwoForm (T z) v w) (N ∩ D) μ)
    (a b : E) : IntegrableOn (fun z => planeLevi (T z) a b f z) D μ := by
  have hterm (u v w : E) :
      IntegrableOn (fun z => cyclicValue ((fderiv ℝ (fderiv ℝ f) z).flip w)
        (T z) u v w) D μ := by
    have hw : ContDiff ℝ 1 (fun z => fderiv ℝ f z w) :=
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hder (z : E) : fderiv ℝ (fun z => fderiv ℝ f z w) z =
        (fderiv ℝ (fderiv ℝ f) z).flip w := by
      rw [fderiv_clm_apply ((hf.fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num) z) (differentiableAt_const w)]
      simp
    simpa only [hder] using cyclicValue_integrable (D := D) (U := N) (A := T)
      hw (hc.fderiv_apply ℝ w) ((tsupport_fderiv_apply_subset ℝ w).trans hs) hi u v w
  convert (((hterm a (Complex.I • a) b).add (hterm a (Complex.I • a) (Complex.I • b))).add
      (hterm b (Complex.I • b) a)).add (hterm b (Complex.I • b) (Complex.I • a)) using 1
  ext z
  rfl

end KahlerExtension
