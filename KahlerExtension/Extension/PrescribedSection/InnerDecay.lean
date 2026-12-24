module

public import KahlerExtension.Extension.PrescribedSection.InteriorEnergy
public import KahlerExtension.Extension.PrescribedSection.EuclideanLimit

/-!
# Small masses for a single plateau index

In Lemma 3.3 the rate for the Euclidean energy is qualitative.
The choice of the index still precedes the choice of the smooth
test and its positive capacity neighborhood.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D F : Set E} {T : E → E →L[ℂ] E} {θ : E → ℝ} {a b : E} {s : ℝ}
  {γ : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] {p : E} {d : ℝ}

/-- Under the hypotheses of `euclidean_energy_tendsto`, let θ be a second C² cutoff with values in
[0, 1] and support in `F`, such that γ = 1 on the support of θ. For every d > 0 and all large n,
the integral of (θ (1 - η_n))² against the Monge–Ampère density of u is less than d for all unit
Levi tests u on the ball. The index n is chosen before u. -/
theorem inner_ma_decay
    (hF : IsCompact F) (hs : F ⊆ closedBall p s) (hz : μ (F \ D) = 0)
    (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (T z) v)
    (hs1 : s ≤ 1) (hm : HasBoundedMixedMass μ D (closedBall p s) F T a b)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) (ht : tsupport θ ⊆ F)
    (hθb : ∀ z, θ z ∈ Icc (0 : ℝ) 1)
    (hγ : ContDiff ℝ 2 γ) (hγc : HasCompactSupport γ) (hgt : tsupport γ ⊆ F)
    (hγb : ∀ z, γ z ∈ Icc (0 : ℝ) 1) (h1 : ∀ z ∈ tsupport θ, γ z = 1)
    {η : ℕ → E → ℝ} (hη : ∀ n, IsSmoothCutoff D T n (η n))
    (hl : ∀ x ∈ D, ∀ᶠ n in atTop, η n x = 1)
    (hd : 0 < d) :
    ∀ᶠ n in atTop, ∀ u : E → ℝ, IsUnitLeviTest (closedBall p s) u →
      (∫ z, (θ z * (1 - η n z)) ^ 2 * planeMongeAmpere u a b z ∂μ) < d := by
  have henergy := euclidean_energy_tendsto hF hs hz hp hs1 hm ha hb hab hγ hγc hgt hγb hη hl
  obtain ⟨M, hM, hmass⟩ := hm
  obtain ⟨K, hK, hder⟩ := compact_dz_bound hθ hθc
  have hpow : Tendsto (fun n : ℕ => ((4 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 4⁻¹ by norm_num)
      (show (4 : ℝ)⁻¹ < 1 by norm_num)
    simpa only [inv_pow] using hh
  have hlim : Tendsto (fun n : ℕ => 8 * (2 * (((4 : ℝ) ^ n)⁻¹ * M) + 2 * K *
      (8 * (∫ z, planeEnergy (ContinuousLinearMap.id ℂ E) a b
        (fderiv ℝ (fun z => γ z * (1 - η n z)) z)
        (fderiv ℝ (fun z => γ z * (1 - η n z)) z) ∂μ)))) atTop (𝓝 0) := by
    have hh := (((hpow.mul_const M).const_mul 2).add ((henergy.const_mul 8).const_mul (2 * K))).const_mul 8
    simpa using hh
  filter_upwards [hlim.eventually (eventually_lt_nhds hd)] with n hn
  intro u hu
  obtain ⟨hi, hM'⟩ := hmass u hu
  let g : E → ℝ := fun z => γ z * (1 - η n z)
  have hg : ContDiff ℝ 2 g := hγ.mul (contDiff_const.sub ((hη n).1.of_le (by simp)))
  have hgc : HasCompactSupport g := hγc.mul_right
  have hgs : tsupport g ⊆ closedBall p s := tsupport_mul_subset_left.trans (hgt.trans hs)
  have he (z : E) (hz : z ∈ tsupport θ) : g z = 1 - η n z := by simp [g, h1 z hz]
  have hh := interior_ma_bound hF hs hz hp hθ hθc ht hθb hder hK hu (hη n) hi hM' hg hgc hgs he
  exact lt_of_le_of_lt hh hn

end KahlerExtension
