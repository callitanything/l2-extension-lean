module

public import KahlerExtension.Localization.MAContinuity

/-!
# An upper bound off a compact obstacle

In the smooth comparison in Proposition 4.1, mass is estimated by
a tested integral and the error on one compact outside the obstacle.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {s : ℝ} {u : E → ℝ} {μ : Measure E}
  [μ.IsAddHaarMeasure] {p : E} {β : E → ℝ} {L : Set E}

/-- Let u be a bounded smooth plurisubharmonic test on the closed s-ball, and let f and β ≥ 0 be
C² functions with compact support in the open s-ball. Suppose that on this ball f ≤ 1 and the
compact set L contains the points where f > 0 and β ≤ 1/2. Then the integral of f times the
Monge–Ampère density of u is at most twice the integral of β times that density plus its integral
over L. -/
theorem weighted_mass_upper (hu : IsUnitLeviTest (closedBall p s) u)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (hfS : tsupport f ⊆ ball p s)
    (hβ : ContDiff ℝ 2 β) (hβc : HasCompactSupport β) (hβS : tsupport β ⊆ ball p s)
    (hβ0 : ∀ z, 0 ≤ β z)
    (hL : IsCompact L) (hLs : L ⊆ closedBall p s)
    (hcf : ∀ z ∈ ball p s, f z ≤ 1 ∧ (0 < f z → β z ≤ 1 / 2 → z ∈ L)) (a b : E) :
    (∫ z, f z * planeMongeAmpere u a b z ∂μ) ≤
      2 * (∫ z, β z * planeMongeAmpere u a b z ∂μ) +
        ∫ z in L, planeMongeAmpere u a b z ∂μ := by
  let m : E → ℝ := planeMongeAmpere u a b
  have hfi : Integrable (fun z => f z * m z) μ := (ma_by_parts (μ := μ) hu.1 hf hfc a b).2.1
  have hβi : Integrable (fun z => β z * m z) μ := (ma_by_parts (μ := μ) hu.1 hβ hβc a b).2.1
  have hmi : IntegrableOn m L μ := unit_integrableOn (μ := μ) hu (isCompact_closedBall p s) hLs a b
  have hLi : Integrable (L.indicator m) μ := hmi.integrable_indicator hL.measurableSet
  have hpoint (z : E) : f z * m z ≤ 2 * (β z * m z) + L.indicator m z := by
    by_cases hz : z ∈ ball p s
    · have hm : 0 ≤ m z := hu.planeMongeAmpere_nonneg a b (ball_subset_closedBall hz)
      have hf1 := (hcf z hz).1
      by_cases hLz : z ∈ L
      · rw [indicator_of_mem hLz]
        nlinarith [mul_nonneg (hβ0 z) hm, mul_nonneg (show 0 ≤ 1 - f z by linarith) hm]
      · rw [indicator_of_notMem hLz]
        by_cases hfpos : 0 < f z
        · have hb : 1 / 2 < β z := lt_of_not_ge (fun hb => hLz ((hcf z hz).2 hfpos hb))
          have hmul := mul_nonneg (show 0 ≤ 2 * β z - f z by linarith) hm
          nlinarith
        · have hmul := mul_nonneg (hβ0 z) hm
          have hfneg := mul_nonpos_of_nonpos_of_nonneg (show f z ≤ 0 by linarith) hm
          linarith
    · have hfz : f z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hfS h))
      have hβz : β z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hβS h))
      rw [hfz, hβz]
      simp only [zero_mul]
      by_cases hLz : z ∈ L
      · rw [indicator_of_mem hLz]
        simpa [m] using hu.planeMongeAmpere_nonneg a b (hLs hLz)
      · simp [hLz]
  have hi := integral_mono hfi ((hβi.const_mul 2).add hLi) hpoint
  change (∫ z, f z * m z ∂μ) ≤ ∫ z, 2 * (β z * m z) + L.indicator m z ∂μ at hi
  rw [integral_add (hβi.const_mul 2) hLi, integral_const_mul,
    integral_indicator hL.measurableSet] at hi
  exact hi

end KahlerExtension
