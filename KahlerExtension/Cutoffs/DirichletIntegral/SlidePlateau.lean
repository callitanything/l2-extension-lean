module

public import KahlerExtension.Cutoffs.DirichletIntegral.Saturation
public import KahlerExtension.Foundations.Averages.Slide
public import KahlerExtension.Foundations.AffineSection.Volume
public import KahlerExtension.Cutoffs.DirichletIntegral.SatBound

/-!
# Two integral estimates for a translated plateau

For Lemma 3.4(b), the test is one on the smaller ball at the
target and supported on a ball where the input is bounded at
the anchor. The latter bound is uniform in the saturation index.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {M r : ℝ} {k : E → ℝ} {y : E}

/-- Let u ≥ 0 be measurable, and let k be continuous with values in [0, 1], compact support in
the r-ball about 0, and value 1 on the closed ball of radius r / 2. The integral of each
saturation of u over the ball of radius r / 2 about x is at most its convolution with k at x. If
u ≤ M on the closed r-ball about y, that convolution at y is at most M times the volume of this
ball, for every index n. -/
theorem slide_plateau (hu : Measurable u) (hu0 : ∀ z, 0 ≤ u z)
    (hk : Continuous k) (hkc : HasCompactSupport k)
    (hks : tsupport k ⊆ ball (0 : E) r)
    (hkb : ∀ z, k z ∈ Icc (0 : ℝ) 1)
    (hk1 : EqOn k (fun _ => 1) (closedBall (0 : E) (r / 2)))
    (hM : 0 ≤ M) (hy : ∀ z ∈ closedBall y r, u z ≤ M)
    (x : E) (n : ℕ) :
    (∫ z in ball x (r / 2), saturation n (u z) ∂complexVolume E) ≤ slide (complexVolume E) (saturation n ∘ u) k x ∧
    slide (complexVolume E) (saturation n ∘ u) k y ≤ M * (complexVolume E).real (closedBall y r) := by
  let q : E → ℝ := saturation n ∘ u
  let μ := complexVolume E
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hq : LocallyIntegrable q μ := sat_locallyIntegrable hu hu0 n
  have hq0 (z : E) : 0 ≤ q z := (saturation_bounds n (hu0 z)).1
  have hqi : IntegrableOn q (ball x (r / 2)) μ :=
    (hq.integrableOn_isCompact (isCompact_closedBall x (r / 2))).mono_set ball_subset_closedBall
  have hprod (a : E) : Integrable (fun z => q z * k (a - z)) μ := by
    change ConvolutionExistsAt q k a (ContinuousLinearMap.lsmul ℝ ℝ) μ
    exact hkc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hq hk a
  have htest : Integrable ((ball x (r / 2)).indicator q) μ :=
    (integrable_indicator_iff isOpen_ball.measurableSet).2 hqi
  have hlower : (∫ z, (ball x (r / 2)).indicator q z ∂μ) ≤
      ∫ z, q z * k (x - z) ∂μ := by
    apply integral_mono htest (hprod x)
    intro z
    by_cases hz : z ∈ ball x (r / 2)
    · have hzx : x - z ∈ closedBall (0 : E) (r / 2) := by
        have hnorm : ‖z - x‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hz
        simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hnorm.le
      simp [indicator_of_mem hz, hk1 hzx]
    · simp only [indicator_of_notMem hz]
      exact mul_nonneg (hq0 z) (hkb (x - z)).1
  have hclosed : IsCompact (closedBall y r) := isCompact_closedBall y r
  have hconst : Integrable ((closedBall y r).indicator (fun _ => M)) μ :=
    (integrable_indicator_iff hclosed.measurableSet).2 (integrableOn_const hclosed.measure_ne_top)
  have hupper : (∫ z, q z * k (y - z) ∂μ) ≤
      ∫ z, (closedBall y r).indicator (fun _ => M) z ∂μ := by
    apply integral_mono (hprod y) hconst
    intro z
    by_cases hz : z ∈ closedBall y r
    · rw [indicator_of_mem hz]
      have hqM : q z ≤ max M 0 :=
        (saturation_bounds n (hu0 z)).2.1.trans ((hy z hz).trans (le_max_left M 0))
      rw [max_eq_left hM] at hqM
      exact (mul_le_of_le_one_right (hq0 z) (hkb (y - z)).2).trans hqM
    · rw [indicator_of_notMem hz]
      have hnot : y - z ∉ tsupport k := by
        intro hmem
        have hh := hks hmem
        apply hz
        have hnorm : ‖y - z‖ < r := by simpa [mem_ball, dist_eq_norm] using hh
        simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hnorm.le
      simp [image_eq_zero_of_notMem_tsupport hnot]
  constructor
  · rw [integral_indicator isOpen_ball.measurableSet] at hlower
    exact hlower
  · rw [integral_indicator hclosed.measurableSet] at hupper
    change (∫ z, q z * k (y - z) ∂μ) ≤ M * μ.real (closedBall y r)
    simpa [integral_const, smul_eq_mul, mul_comm] using hupper

end KahlerExtension
