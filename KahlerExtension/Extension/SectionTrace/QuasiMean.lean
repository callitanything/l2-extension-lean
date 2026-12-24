module

public import KahlerExtension.Foundations.Averages.KernelFamily
public import KahlerExtension.Foundations.Plurisubharmonic.LeviPSH

/-!
# An upper estimate from a lower Levi bound

The translated masses in Lemma 7.1 are nonnegative. Adding a
quadratic corrects their Levi sign on a ball of fixed radius.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {r : ℝ} [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {B : ℝ}

/-- For a point x, a radius r > 0 and numbers B ≥ 0 and M there is a constant C such that F(x) ≤ C
for every nonnegative integrable C² function F with integral at most M and with Levi form at least
-B |·|² on the ball about x of radius r. -/
theorem exists_point_mass_bound (μ : Measure E) [μ.IsAddHaarMeasure] (x : E)
    (hr : 0 < r) (hB : 0 ≤ B) (M : ℝ) :
    ∃ C : ℝ, ∀ F : E → ℝ, ContDiff ℝ 2 F → (∀ z, 0 ≤ F z) → Integrable F μ →
      (∫ z, F z ∂μ) ≤ M →
      (∀ y ∈ ball x r, ∀ v : E, -(B * ‖v‖ ^ 2) ≤ leviValue F y v) → F x ≤ C := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨k, hk, hkc, hks, hk0, hki, hkrot⟩ := exists_positive_kernel μ (r := r / 2) (by linarith)
  obtain ⟨Ck, hCk⟩ := hk.continuous.bounded_above_of_compact_support hkc
  have hCk0 : 0 ≤ Ck := (norm_nonneg (k 0)).trans (hCk 0)
  have hkle (z : E) : k z ≤ Ck :=
    (le_abs_self (k z)).trans (by simpa [Real.norm_eq_abs] using hCk z)
  refine ⟨Ck * M + B * r ^ 2, ?_⟩
  intro F hF hF0 hFi hFM hlev
  let q : E → ℝ := fun z => ‖z - x‖ ^ 2
  let G : E → ℝ := fun z => F z + B * q z
  have hq : ContDiff ℝ 2 q := (contDiff_id.sub contDiff_const).norm_sq ℂ
  have hG : ContDiff ℝ 2 G := hF.add (contDiff_const.mul hq)
  have hG0 (z : E) : 0 ≤ G z := add_nonneg (hF0 z) (mul_nonneg hB (sq_nonneg _))
  have hpsh : IsPSHOn (fun z => (G z : EReal)) (ball x r) := by
    apply isPSHOn_of_levi hG
    intro z hz v
    have he : leviValue G z v = leviValue F z v + B * ‖v‖ ^ 2 := by
      change leviValue (fun z => F z + B * q z) z v = _
      rw [leviValue_add hF.contDiffAt (contDiff_const.mul hq).contDiffAt,
        leviValue_const_mul B hq.contDiffAt]
      simp [q, leviValue_norm_sub_sq]
    rw [he]
    linarith [hlev z hz v]
  obtain ⟨H, hH⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hG.continuous.continuousOn
  have hb (z : E) (hz : z ∈ ball x r) : G z ∈ Icc 0 H :=
    ⟨hG0 z, (le_abs_self (G z)).trans (by simpa [Real.norm_eq_abs] using hH z (ball_subset_closedBall hz))⟩
  have hsmall : closedBall x (r / 2) ⊆ ball x r := closedBall_subset_ball (by linarith)
  have hmean := le_slide isOpen_ball hpsh hG.continuous.measurable hb hk hkc hks hk0 hki hkrot
    (by linarith) hsmall
  have hGx : G x = F x := by simp [G, q]
  rw [hGx] at hmean
  have hkx : Integrable (fun z => k (x - z)) μ :=
    (hk.continuous.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (hkc.comp_homeomorph (Homeomorph.subLeft x))
  have hGi : Integrable (fun z => G z * k (x - z)) μ :=
    (hG.continuous.mul (hk.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hkc.comp_homeomorph (Homeomorph.subLeft x)).mul_left
  have hboundi : Integrable (fun z => Ck * F z + (B * r ^ 2) * k (x - z)) μ :=
    (hFi.const_mul Ck).add (hkx.const_mul (B * r ^ 2))
  have hpoint (z : E) : G z * k (x - z) ≤ Ck * F z + (B * r ^ 2) * k (x - z) := by
    by_cases hz : x - z ∈ tsupport k
    · have hnorm : ‖z - x‖ ≤ r / 2 := by
        have hh := hks hz
        simpa [mem_closedBall, dist_zero_right, norm_sub_rev] using hh
      have hqle : q z ≤ r ^ 2 := by
        dsimp [q]
        nlinarith [norm_nonneg (z - x)]
      have hh1 := mul_le_mul_of_nonneg_left (hkle (x - z)) (hF0 z)
      have hh2 := mul_le_mul_of_nonneg_left hqle hB
      have hh3 := mul_le_mul_of_nonneg_right hh2 (hk0 (x - z))
      dsimp [G]
      nlinarith
    · have hkzero := image_eq_zero_of_notMem_tsupport hz
      simp only [hkzero, mul_zero, add_zero]
      exact mul_nonneg hCk0 (hF0 z)
  have hcomp := integral_mono hGi hboundi hpoint
  have hkint : (∫ z, k (x - z) ∂μ) = 1 := by
    rw [integral_sub_left_eq_self k μ x, hki]
  rw [integral_add (hFi.const_mul Ck) (hkx.const_mul (B * r ^ 2)),
    integral_const_mul, integral_const_mul, hkint] at hcomp
  change F x ≤ Ck * M + B * r ^ 2
  have hmul := mul_le_mul_of_nonneg_left hFM hCk0
  change F x ≤ ∫ z, G z * k (x - z) ∂μ at hmean
  linarith

end KahlerExtension
