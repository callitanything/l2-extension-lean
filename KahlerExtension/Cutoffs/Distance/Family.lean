module

public import KahlerExtension.Cutoffs.Distance.Tangent
public import KahlerExtension.Cutoffs.Distance.Global
public import KahlerExtension.Foundations.Weak.SmallCutoffs
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Estimates needed for the weak extension argument

The directional version of the control on the boundary term in Lemma 3.1(b)
of the manuscript. For each vector v the majorant w is allowed to depend on v
and the ball. In the metric application it is twice the quadratic form in v.
The exceptional set can depend on the radius.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E]

variable [FiniteDimensional ℂ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {D B : Set E} {ρ : E → ℝ} {q : E → E → ℝ}

/-- Let ρ be locally Lipschitz on the open set D with one-sided speed at most √(2 q(x, v)) in
every direction, where q is a nonnegative quadratic form in v satisfying q(x, a v) = |a|² q(x,
v). If the sublevel ρ ≤ R in D is compact, then at almost every point of D the distance cutoff
satisfies |∂χ(v)|² ≤ q(x, v) / (2 R²) for all v. -/
theorem cutoff_dzPart_ae (hD : IsOpen D) (hρ : LocallyLipschitzOn D ρ)
    {R : ℝ} (hR : 0 < R) (hc : IsCompact (D ∩ {z | ρ z ≤ R}))
    {q : E → E → ℝ}
    (hq : ∀ x ∈ D, ∀ (a : ℂ) (v : E), q x (a • v) = Complex.normSq a * q x v)
    (hq0 : ∀ x ∈ D, ∀ v, 0 ≤ q x v)
    (hs : ∀ x ∈ D, ∀ v, ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
      |ρ (x + t • v) - ρ x| ≤ t * (Real.sqrt (2 * q x v) + ε)) :
    ∀ᵐ x ∂μ.restrict D, ∀ v, Complex.normSq (dzPart (fderiv ℝ (cutoff D ρ R) x) v) ≤
      (1 / 2 : ℝ) * (R⁻¹) ^ 2 * q x v := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨K, hK⟩ := cutoff_lipschitz hD hρ hR hc
  have hdiff : ∀ᵐ x ∂μ, DifferentiableAt ℝ (cutoff D ρ R) x :=
    hK.ae_differentiableAt
  filter_upwards [ae_restrict_of_ae hdiff, ae_restrict_mem hD.measurableSet] with x hdx hx v
  exact cutoff_dzPart_le hD hx hR (hq x hx) (hq0 x hx) hdx (hs x hx) v

/-- Let ρ ≥ 0 be locally Lipschitz on the open set D with compact sublevels and one-sided speed
at most √(2 q(x, v)), where q ≥ 0 and q(x, a v) = |a|² q(x, v). If x ↦ q(x, v) is integrable on B
∩ D for every v, then D has a family of small cutoffs for the test set B. -/
theorem hasSmallCutoffs_of_speed (hD : IsOpen D) (hρ : LocallyLipschitzOn D ρ)
    (hn : ∀ x ∈ D, 0 ≤ ρ x) (hc : ∀ R, 0 < R → IsCompact (D ∩ {z | ρ z ≤ R}))
    (hq : ∀ x ∈ D, ∀ (a : ℂ) (v : E), q x (a • v) = Complex.normSq a * q x v)
    (hq0 : ∀ x ∈ D, ∀ v, 0 ≤ q x v)
    (hs : ∀ x ∈ D, ∀ v, ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
      |ρ (x + t • v) - ρ x| ≤ t * (Real.sqrt (2 * q x v) + ε))
    (hint : ∀ v, IntegrableOn (fun x => q x v) (B ∩ D) μ) :
    HasSmallCutoffs μ D B := by
  let χ : ℝ → E → ℝ := fun R => cutoff D ρ R
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  refine ⟨χ, ?_, ?_, ?_⟩
  · intro R hR
    refine ⟨cutoff_lipschitz hD hρ hR (hc R hR), ?_, ?_⟩
    · exact (tsupport_cutoff_subset hR (hc R hR)).trans inter_subset_left
    · intro x
      rw [abs_of_nonneg cutoff_nonneg]
      exact cutoff_le_one hn hR
  · intro x hx
    simpa [χ, hx] using tendsto_cutoff D ρ x
  · intro v
    refine ⟨fun x => 2 * q x v, (hint v).const_mul 2, ?_⟩
    intro R hR
    obtain ⟨K, hK⟩ := cutoff_lipschitz hD hρ hR (hc R hR)
    have hdiff : ∀ᵐ x ∂μ, DifferentiableAt ℝ (cutoff D ρ R) x := hK.ae_differentiableAt
    have hphase := cutoff_dzPart_ae (μ := μ) hD hρ hR (hc R hR) hq hq0 hs
    have hphase' : ∀ᵐ x ∂μ.restrict (B ∩ D), ∀ v,
        Complex.normSq (dzPart (fderiv ℝ (cutoff D ρ R) x) v) ≤
          (1 / 2 : ℝ) * (R⁻¹) ^ 2 * q x v :=
      ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hphase
    filter_upwards [ae_restrict_of_ae hdiff, hphase'] with x hdx hpx
    have hnorm := norm_barD_ofReal_sq hdx v
    have hbound := hpx v
    rw [normSq_dzPart] at hbound
    have hsq := mul_le_mul_of_nonneg_left (show
      (fderiv ℝ (cutoff D ρ R) x v) ^ 2 +
        (fderiv ℝ (cutoff D ρ R) x (Complex.I • v)) ^ 2 ≤
          2 * (R⁻¹) ^ 2 * q x v by linarith) (sq_nonneg R)
    have hcancel : R ^ 2 * (R⁻¹) ^ 2 = 1 := by field_simp
    change (R * ‖barD (fun y => (cutoff D ρ R y : ℂ)) x v‖) ^ 2 ≤ 2 * q x v
    rw [mul_pow, hnorm]
    calc
      _ ≤ R ^ 2 * (2 * (R⁻¹) ^ 2 * q x v) := hsq
      _ = 2 * (R ^ 2 * (R⁻¹) ^ 2) * q x v := by ring
      _ = 2 * q x v := by rw [hcancel]; ring

end KahlerExtension
