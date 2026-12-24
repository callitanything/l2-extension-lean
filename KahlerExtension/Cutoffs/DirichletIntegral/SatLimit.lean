module

public import KahlerExtension.Cutoffs.DirichletIntegral.SatBound

/-!
# Removing the saturation

A step of Lemma 3.4(b). A directional bound that holds for all saturations of an integrable
function with one constant holds for the function itself with the same constant.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {N V : Set E} {u : E → ℝ} {v : E} {C : ℝ}

/-- Let u ≥ 0 be measurable and integrable on V ⊆ N. If all saturations of u satisfy the
directional bound on N with the same constant C, then u satisfies it on V with constant C. -/
theorem DirectionalBound.of_saturation (hum : Measurable u) (hu0 : ∀ z, 0 ≤ u z)
    (hi : IntegrableOn u V (complexVolume E)) (hV : V ⊆ N)
    (h : ∀ n, DirectionalBound N (saturation n ∘ u) v C) :
    DirectionalBound V u v C := by
  intro g hg hgc hgs
  let S : Set E := tsupport g
  let d : E → ℝ := fun z => fderiv ℝ g z v
  have hd : Continuous d := (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨B, hB⟩ := hd.bounded_above_of_compact_support (hgc.fderiv_apply ℝ v)
  have hUi : Integrable (S.indicator u) (complexVolume E) :=
    (hi.mono_set hgs).integrable_indicator hgc.measurableSet
  have hdomint : Integrable (fun z => B * |S.indicator u z|) (complexVolume E) :=
    hUi.abs.const_mul B
  have hstrong (n : ℕ) : AEStronglyMeasurable
      (fun z => saturation n (u z) * d z) (complexVolume E) :=
    (((saturation_smooth n).continuous.measurable.comp hum).aestronglyMeasurable).mul
      hd.aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ z ∂complexVolume E,
      ‖saturation n (u z) * d z‖ ≤ B * |S.indicator u z| := by
    filter_upwards with z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (saturation_bounds n (hu0 z)).1, abs_of_nonneg (hu0 z)]
      have hh := mul_le_mul (saturation_bounds n (hu0 z)).2.1 (hB z) (norm_nonneg (d z)) (hu0 z)
      nlinarith
    · have he : d z = 0 := by
        dsimp [d]
        exact congrFun (congrArg DFunLike.coe (fderiv_of_notMem_tsupport ℝ hz)) v
      simp [hz, he]
  have hpint : Integrable (fun z => u z * d z) (complexVolume E) := by
    apply hdomint.mono' (hum.aestronglyMeasurable.mul hd.aestronglyMeasurable)
    filter_upwards with z
    change ‖u z * d z‖ ≤ B * |S.indicator u z|
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, norm_mul, Real.norm_eq_abs]
      have hh := mul_le_mul_of_nonneg_left (hB z) (abs_nonneg (u z))
      nlinarith
    · have he : d z = 0 := by
        dsimp [d]
        exact congrFun (congrArg DFunLike.coe (fderiv_of_notMem_tsupport ℝ hz)) v
      simp [hz, he]
  refine ⟨hpint, ?_⟩
  have hlim : ∀ᵐ z ∂complexVolume E,
      Tendsto (fun n => saturation n (u z) * d z) atTop (𝓝 (u z * d z)) :=
    Filter.Eventually.of_forall (fun z => (saturation_tendsto (u z)).mul_const (d z))
  have hconv := tendsto_integral_of_dominated_convergence (fun z => B * |S.indicator u z|)
    hstrong hdomint hdom hlim
  have habs := continuous_abs.continuousAt.tendsto.comp hconv
  apply le_of_tendsto habs
  filter_upwards with n
  exact (h n g hg hgc (hgs.trans hV)).2

end KahlerExtension
