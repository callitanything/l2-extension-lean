module

public import KahlerExtension.Extension.PrescribedSection.EuclideanTest
public import KahlerExtension.Extension.PrescribedSection.ProductBound
public import KahlerExtension.Cutoffs.PolarDefect.CutoffError
public import KahlerExtension.Extension.PrescribedSection.MixedMass

/-!
# Energy decay on the larger compact support

Apply the mixed estimate for Lemma 3.3 to the Euclidean
quadratic. Nullity from Lemma 3.1 yields convergence of the
unweighted term with no assertion about its rate.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D F : Set E} {T : E → E →L[ℂ] E} {a b : E} {s : ℝ} {γ : E → ℝ}
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : E}

/-- Let `F` be a compact subset of a closed ball of radius at most 1, with `F \ D` a null set and
with bounded mixed mass on `F` along the orthonormal pair (a, b). Let γ be a C² cutoff with values
in [0, 1] and support in `F`, and let η_n be the smooth cutoffs of Lemma 3.1(a), eventually 1 at
each point of `D`. Then the Euclidean energy of γ (1 - η_n) tends to zero. -/
theorem euclidean_energy_tendsto
    (hF : IsCompact F) (hs : F ⊆ closedBall p s) (hz : μ (F \ D) = 0)
    (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (T z) v)
    (hs1 : s ≤ 1) (hm : HasBoundedMixedMass μ D (closedBall p s) F T a b)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hγ : ContDiff ℝ 2 γ) (hγc : HasCompactSupport γ) (ht : tsupport γ ⊆ F)
    (hγb : ∀ z, γ z ∈ Icc (0 : ℝ) 1)
    {η : ℕ → E → ℝ} (hη : ∀ n, IsSmoothCutoff D T n (η n))
    (hl : ∀ x ∈ D, ∀ᶠ n in atTop, η n x = 1) :
    let g := fun n z => γ z * (1 - η n z)
    Tendsto (fun n => ∫ z, planeEnergy (ContinuousLinearMap.id ℂ E) a b
      (fderiv ℝ (g n) z) (fderiv ℝ (g n) z) ∂μ) atTop (𝓝 0) := by
  obtain ⟨K, hK, hd⟩ := compact_dz_bound hγ hγc
  obtain ⟨M, hM, hmass⟩ := hm
  let u : E → ℝ := fun z => ‖z - p‖ ^ 2
  have hu : IsUnitLeviTest (closedBall p s) u := euclidean_levi_test p hs1
  obtain ⟨hi, hbnd⟩ := hmass u hu
  have hzγ : μ (tsupport γ \ D) = 0 := measure_mono_null
    (show tsupport γ \ D ⊆ F \ D from fun z hz => ⟨ht hz.1, hz.2⟩) hz
  have herr := cutoff_error_tendsto hγc hzγ hη hl
  have hpow : Tendsto (fun n : ℕ => ((4 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 4⁻¹ by norm_num)
      (show (4 : ℝ)⁻¹ < 1 by norm_num)
    simpa only [inv_pow] using hh
  have hright : Tendsto (fun n : ℕ => 2 * (((4 : ℝ) ^ n)⁻¹ * M) +
      (2 * K * 16) * (∫ z in tsupport γ, (1 - η n z) ^ 2 ∂μ)) atTop (𝓝 0) := by
    have hh := ((hpow.mul_const M).const_mul 2).add (herr.const_mul (2 * K * 16))
    simpa using hh
  apply squeeze_zero (fun n => ?_) (fun n => ?_) hright
  · apply integral_nonneg
    intro z
    change 0 ≤ planeEnergy (ContinuousLinearMap.id ℂ E) a b _ _
    rw [planeEnergy_self]
    simp [formValue, inner_self_eq_norm_sq_to_K, pow_two]
    positivity
  · have hh := cutoff_energy_bound hF hs hz hp hγ hγc ht hγb hd hu (hη n) hi hbnd
    simp only [u, euclidean_quadratic_energy] at hh
    have he : (∫ z in tsupport γ, (1 - η n z) ^ 2 *
        planeLevi (ContinuousLinearMap.id ℂ E) a b u z ∂μ) =
        16 * (∫ z in tsupport γ, (1 - η n z) ^ 2 ∂μ) := by
      simp only [u, euclidean_quadratic_density p _ ha hb hab]
      rw [← integral_const_mul]
      congr 1
      funext z
      ring
    rw [he] at hh
    dsimp only
    nlinarith [hh]

end KahlerExtension
