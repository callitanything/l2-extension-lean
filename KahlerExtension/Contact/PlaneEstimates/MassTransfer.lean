module

public import KahlerExtension.Foundations.Plurisubharmonic.Fatou

/-!
# Transferring a bound by a sequence of Stokes tests

In Lemma 6.1(a), U and V are the two sides of the pointwise test
before integration. Eventual domination is enough, with a smaller
constant than the limiting lower bound for the Levi form.
-/

public section

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Let U_j and V_j be integrable with equal integrals, U_j ≥ 0, and V_j ≤ K f on `F` and V_j ≤ 0
off `F`. If at almost every point of `N` one has f ≤ c U_j for all large j, then the integral of
the positive part of f over `N` is at most c K times its integral over `F`. The index from which
the lower bound holds may depend on the point. -/
theorem mass_transfer_of_tests {N F : Set X} (hF : MeasurableSet F)
    {f : X → ℝ} {U V : ℕ → X → ℝ} {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hint : ∀ j, Integrable (U j) μ ∧ Integrable (V j) μ)
    (heq : ∀ j, (∫ x, U j x ∂μ) = ∫ x, V j x ∂μ)
    (hp : ∀ j, ∀ᵐ x ∂μ, 0 ≤ U j x)
    (hl : ∀ᵐ x ∂μ.restrict N, ∀ᶠ j in atTop, f x ≤ c * U j x)
    (hu : ∀ j, ∀ᵐ x ∂μ, V j x ≤ K * F.indicator f x) :
    (∫⁻ x in N, ENNReal.ofReal (f x) ∂μ) ≤
      ENNReal.ofReal c * ENNReal.ofReal K * ∫⁻ x in F, ENNReal.ofReal (f x) ∂μ := by
  let A : ℕ → X → ℝ≥0∞ := fun j x => ENNReal.ofReal (c * U j x)
  have hmeas (j : ℕ) : AEMeasurable (A j) (μ.restrict N) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable ((hint j).1.const_mul c).aemeasurable).mono_ac
      Measure.restrict_le_self.absolutelyContinuous
  have hVbound (j : ℕ) : ENNReal.ofReal (∫ x, V j x ∂μ) ≤
      ENNReal.ofReal K * ∫⁻ x in F, ENNReal.ofReal (f x) ∂μ := by
    have hvmax : Integrable (fun x => max (V j x) 0) μ := (hint j).2.sup (integrable_zero X ℝ μ)
    calc
      ENNReal.ofReal (∫ x, V j x ∂μ) ≤ ENNReal.ofReal (∫ x, max (V j x) 0 ∂μ) :=
        ENNReal.ofReal_le_ofReal (integral_mono_ae (hint j).2 hvmax
          (Eventually.of_forall (fun x => le_max_left _ _)))
      _ = ∫⁻ x, ENNReal.ofReal (max (V j x) 0) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hvmax (Eventually.of_forall (fun x => le_max_right _ _))
      _ = ∫⁻ x, ENNReal.ofReal (V j x) ∂μ := by
        apply lintegral_congr
        intro x
        simp
      _ ≤ ∫⁻ x, ENNReal.ofReal (K * F.indicator f x) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hu j] with x hx
        exact ENNReal.ofReal_le_ofReal hx
      _ = ENNReal.ofReal K * ∫⁻ x in F, ENNReal.ofReal (f x) ∂μ := by
        simp_rw [ENNReal.ofReal_mul hK]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hF]
        congr 1
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ F <;> simp [hx]
  calc
    (∫⁻ x in N, ENNReal.ofReal (f x) ∂μ) ≤
        ∫⁻ x in N, Filter.liminf (fun j => A j x) atTop ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hl] with x hx
      exact (Filter.le_liminf_of_le) (hx.mono fun _ hj => ENNReal.ofReal_le_ofReal hj)
    _ ≤ Filter.liminf (fun j => ∫⁻ x in N, A j x ∂μ) atTop :=
      lintegral_liminf_le' hmeas
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal K * ∫⁻ x in F, ENNReal.ofReal (f x) ∂μ := by
      apply Filter.liminf_le_of_frequently_le'
      apply Filter.Frequently.of_forall
      intro j
      calc
        (∫⁻ x in N, A j x ∂μ) ≤ ∫⁻ x, A j x ∂μ :=
          lintegral_mono' Measure.restrict_le_self le_rfl
        _ = ENNReal.ofReal c * ENNReal.ofReal (∫ x, U j x ∂μ) := by
          simp_rw [A, ENNReal.ofReal_mul hc]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← ofReal_integral_eq_lintegral_ofReal (hint j).1 (hp j)]
        _ = ENNReal.ofReal c * ENNReal.ofReal (∫ x, V j x ∂μ) := by rw [heq j]
        _ ≤ _ := by
          calc
            _ ≤ ENNReal.ofReal c * (ENNReal.ofReal K * ∫⁻ x in F, ENNReal.ofReal (f x) ∂μ) := by
              gcongr
              exact hVbound j
            _ = _ := by rw [mul_assoc]

end KahlerExtension
