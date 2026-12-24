module

public import KahlerExtension.Foundations.Current.Form
public import KahlerExtension.Cutoffs.Distance.Family
public import KahlerExtension.Foundations.Current.Energy

/-!
# From finite trace mass to small cutoffs

In Lemma 3.1(b) of the manuscript it is enough to require finite trace mass
on the part of the ball inside the domain. No bound on the eigenvalues
near the missing set is assumed.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {m : ℕ} {A : E → E →L[ℂ] E} {B D : Set E} {ρ : E → ℝ}

omit [FiniteDimensional ℂ E] [μ.IsAddHaarMeasure] in
/-- For a continuous nonnegative form on the open set D, finite trace mass on B ∩ D implies
integrability on B ∩ D of the quadratic form in every fixed direction. -/
theorem integrableOn_formValue_of_trace (hD : IsOpen D) (hB : IsOpen B)
    (b : OrthonormalBasis (Fin m) ℂ E)
    (hA : ContinuousOn A D) (hp : ∀ x ∈ D, ∀ v, 0 ≤ formValue (A x) v)
    (hm : (∫⁻ x in B ∩ D, ENNReal.ofReal (traceDensity b (formValue ∘ A) x) ∂μ) < ∞) (v : E) :
    IntegrableOn (fun x => formValue (A x) v) (B ∩ D) μ := by
  let c : ℝ := 2 ^ m * ((m - 1).factorial : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hset : MeasurableSet (B ∩ D) := hB.measurableSet.inter hD.measurableSet
  have hq (w : E) : ContinuousOn (fun x => formValue (A x) w) (B ∩ D) := by
    have ha : ContinuousOn (fun x => A x w) (B ∩ D) :=
      (hA.mono inter_subset_right).clm_apply continuousOn_const
    have hi : ContinuousOn (fun x => inner ℂ w (A x w)) (B ∩ D) := continuousOn_const.inner ha
    exact hi.re
  have htrace : ContinuousOn (traceDensity b (formValue ∘ A)) (B ∩ D) := by
    unfold traceDensity
    exact continuousOn_const.mul (continuousOn_finsetSum _ (fun j _ => hq (b j)))
  have hnon : ∀ᵐ x ∂μ.restrict (B ∩ D), 0 ≤ traceDensity b (formValue ∘ A) x := by
    filter_upwards [ae_restrict_mem hset] with x hx
    change 0 ≤ c * ∑ j, formValue (A x) (b j)
    exact mul_nonneg hc.le (Finset.sum_nonneg fun j _ => hp x hx.2 (b j))
  have hint : IntegrableOn (traceDensity b (formValue ∘ A)) (B ∩ D) μ :=
    ⟨htrace.aestronglyMeasurable hset, (hasFiniteIntegral_iff_ofReal hnon).2 hm⟩
  apply (hint.const_mul (‖v‖ ^ 2 / c)).mono' ((hq v).aestronglyMeasurable hset)
  filter_upwards [ae_restrict_mem hset] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (hp x hx.2 v)]
  have hb := formValue_le_trace b (hp x hx.2) v
  have he : (‖v‖ ^ 2 / c) * traceDensity b (formValue ∘ A) x =
      ‖v‖ ^ 2 * ∑ j, formValue (A x) (b j) := by
    change (‖v‖ ^ 2 / c) * (c * ∑ j, formValue (A x) (b j)) = _
    field_simp
  exact he ▸ hb

/-- Let the form be continuous and nonnegative on the open set D with finite trace mass on B ∩ D.
If ρ ≥ 0 is locally Lipschitz on D with compact sublevels and one-sided speed at most √(2
`formValue (A x) v`), then D has a family of small cutoffs for the test set B. -/
theorem smallCutoffs_of_trace (hD : IsOpen D) (hB : IsOpen B)
    (b : OrthonormalBasis (Fin m) ℂ E)
    (hA : ContinuousOn A D) (hp : ∀ x ∈ D, ∀ v, 0 ≤ formValue (A x) v)
    (hm : (∫⁻ x in B ∩ D, ENNReal.ofReal (traceDensity b (formValue ∘ A) x) ∂μ) < ∞)
    (hρ : LocallyLipschitzOn D ρ) (hn : ∀ x ∈ D, 0 ≤ ρ x)
    (hc : ∀ R, 0 < R → IsCompact (D ∩ {z | ρ z ≤ R}))
    (hs : ∀ x ∈ D, ∀ v, ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
      |ρ (x + t • v) - ρ x| ≤ t * (Real.sqrt (2 * formValue (A x) v) + ε)) :
    HasSmallCutoffs μ D B := by
  apply hasSmallCutoffs_of_speed hD hρ hn hc (q := fun x v => formValue (A x) v)
  · intro x hx a v
    exact formValue_smul (A x) a v
  · exact hp
  · exact hs
  · exact integrableOn_formValue_of_trace hD hB b hA hp hm

end KahlerExtension
