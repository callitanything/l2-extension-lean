module

public import KahlerExtension.Extension.PrescribedSection.MixedMass
public import KahlerExtension.Extension.PrescribedSection.ClosedBound
public import KahlerExtension.Cutoffs.PolarDefect.MassFatou
public import KahlerExtension.Foundations.Plane.Uniform

/-!
# Mixed mass on the core from closed approximations

In Lemma 3.3 on a plane, the trace bound is independent of
the smoothing index and the test. Limits are needed only on the
part of the core inside the domain.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D N F S : Set E} {T : E → E →L[ℂ] E} {θ : E → ℝ} {a b : E}
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Let B_n be nonnegative C¹ fields, classically closed on the open set `N`, whose real two-forms
converge to that of T at each point of `F ∩ D`. Suppose that the integrals of
`formValue (B n) a + formValue (B n) b` over the support of a cutoff θ, equal to 1 on `F` and
supported in `N ∩ S`, are bounded uniformly in n. Then T has bounded mixed mass on `F` along the
orthonormal pair (a, b), for tests on `S`. -/
theorem mixed_mass_limit (hN : IsOpen N) (hF : MeasurableSet (F ∩ D))
    (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) (ht : tsupport θ ⊆ N)
    (hθs : tsupport θ ⊆ S) (hθ0 : ∀ z, 0 ≤ θ z) (h1 : ∀ z ∈ F, θ z = 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (B : ℕ → E → E →L[ℂ] E)
    (hB : ∀ n, ContDiffOn ℝ 1 (B n) N ∧ IsClassicallyClosed N (B n) ∧
      ∀ z v, 0 ≤ formValue (B n z) v)
    (hl : ∀ z ∈ F ∩ D, ∀ v w, Tendsto (fun n => realTwoForm (B n z) v w)
      atTop (𝓝 (realTwoForm (T z) v w)))
    (hbd : ∃ C : ℝ, ∀ n,
      (∫ z in tsupport θ, formValue (B n z) a + formValue (B n z) b ∂μ) ≤ C) :
    HasBoundedMixedMass μ D S F T a b := by
  obtain ⟨K, hK, hupper⟩ := compact_levi_bound hθ hθc
  obtain ⟨C, hC⟩ := hbd
  let M := 8 * K * max 0 C
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M, hM, ?_⟩
  intro u hu
  have hu' : IsUnitLeviTest (tsupport θ) u := ⟨hu.1, fun z hz => hu.2 z (hθs hz)⟩
  let v : ℕ → E → ℝ := fun n z => θ z * planeLevi (B n z) a b u z
  have hv (n : ℕ) := closed_mixed_bound (μ := μ) hN (hB n).1 (hB n).2.1
    (hB n).2.2 hθ hθc ht hθ0 hK hupper ha hb hab hu'
  have hi (n : ℕ) : Integrable (v n) μ := (hv n).1
  have hp (n : ℕ) (z : E) : 0 ≤ v n z := (hv n).2.1 z
  have hbound (n : ℕ) : (∫ z, v n z ∂μ) ≤ M := by
    calc
      _ ≤ 8 * K * (∫ z in tsupport θ, formValue (B n z) a + formValue (B n z) b ∂μ) := (hv n).2.2
      _ ≤ M := mul_le_mul_of_nonneg_left (le_trans (hC n) (le_max_right 0 C)) (by positivity)
  have hlim (z : E) (hz : z ∈ F ∩ D) :
      Tendsto (fun n => v n z) atTop (𝓝 (planeLevi (T z) a b u z)) := by
    have hc (x y k : E) : Tendsto (fun n => cyclicValue ((fderiv ℝ (fderiv ℝ u) z).flip k)
        (B n z) x y k) atTop
        (𝓝 (cyclicValue ((fderiv ℝ (fderiv ℝ u) z).flip k) (T z) x y k)) := by
      unfold cyclicValue
      exact ((tendsto_const_nhds.mul (hl z hz y k)).add
        (tendsto_const_nhds.mul (hl z hz k x))).add
        (tendsto_const_nhds.mul (hl z hz x y))
    have hh := (((hc a (Complex.I • a) b).add (hc a (Complex.I • a) (Complex.I • b))).add
      (hc b (Complex.I • b) a)).add (hc b (Complex.I • b) (Complex.I • a))
    simpa [v, planeLevi, planeHessian, h1 z hz.1] using hh
  exact integral_fatou_core hF hi hp hbound hlim

end KahlerExtension
