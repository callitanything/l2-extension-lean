module

public import KahlerExtension.Foundations.Obstacle.JetModel

/-!
# Average of a quadratic model

In the proof of Lemma 2.2 opposite translates of the model
cancel the linear terms. Averaging adds a constant.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {k : E → ℝ}

/-- Averaging the second-order polynomial `jetModel x c l P` at any scale `d` adds a constant to
it. -/
theorem dilatedAverage_jet (hk : IsAverageKernel μ 1 k) (d : ℝ)
    (x : E) (c : ℝ) (l : E →L[ℝ] ℝ) (P : E →L[ℝ] E →L[ℝ] ℝ) :
    ∃ a : ℝ, dilatedAverage μ k d (jetModel x c l P) = fun z => jetModel x c l P z + a := by
  let a : ℝ := ∫ y, (P (d • y) (d • y) / 2) * k y ∂μ
  refine ⟨a, ?_⟩
  funext z
  let f : E → ℝ := fun y => jetModel x c l P (z - d • y) * k y
  let g : E → ℝ := fun y => jetModel x c l P (z + d • y) * k y
  let q : E → ℝ := fun y => (P (d • y) (d • y) / 2) * k y
  have hf : Integrable f μ :=
    ((jetModel_contDiff.continuous.comp (continuous_const.sub (continuous_const.smul continuous_id))).mul hk.2.1.continuous).integrable_of_hasCompactSupport hk.2.2.1.mul_left
  have hg : Integrable g μ :=
    ((jetModel_contDiff.continuous.comp (continuous_const.add (continuous_const.smul continuous_id))).mul hk.2.1.continuous).integrable_of_hasCompactSupport hk.2.2.1.mul_left
  have hq : Integrable q μ := by
    have hh : Continuous (fun y : E => P (d • y) (d • y) / 2) := by fun_prop
    exact (hh.mul hk.2.1.continuous).integrable_of_hasCompactSupport hk.2.2.1.mul_left
  have hki : Integrable k μ := hk.2.1.continuous.integrable_of_hasCompactSupport hk.2.2.1
  have hneg (y : E) : k (-y) = k y := by
    have hh := hk.2.2.2.2.2.2 (-1 : ℂ) (by simp) y
    simpa using hh
  have heq : (∫ y, g y ∂μ) = ∫ y, f y ∂μ := by
    have hh := integral_neg_eq_self (μ := μ) f
    calc
      _ = ∫ y, f (-y) ∂μ := by
        apply integral_congr_ae
        filter_upwards with y
        simp [f, g, hneg]
      _ = _ := hh
  have hpoint (y : E) : f y + g y = 2 * (jetModel x c l P z * k y + q y) := by
    have hp : z + d • y - x = (z - x) + d • y := by abel
    have hm : z - d • y - x = (z - x) - d • y := by abel
    dsimp [f, g, q, jetModel]
    rw [hp, hm]
    simp only [map_add, map_sub, add_apply, sub_apply]
    ring
  have hh := integral_congr_ae (Eventually.of_forall hpoint) (μ := μ)
  rw [integral_add hf hg, heq, integral_const_mul,
    integral_add (hki.const_mul (jetModel x c l P z)) hq, integral_const_mul, hk.2.2.2.2.2.1] at hh
  change (∫ y, f y ∂μ) = jetModel x c l P z + a
  dsimp [a, q] at *
  linarith

end KahlerExtension
