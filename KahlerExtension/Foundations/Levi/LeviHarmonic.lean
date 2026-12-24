module

public import KahlerExtension.Foundations.Levi.LocalLevi
public import KahlerExtension.Foundations.Plurisubharmonic.DiscMean

/-!
# The real part of a holomorphic function

Lemma 5.6 uses the vanishing of the Levi form along a complex
line. Apply the mean value theorem before taking the quadratic limit.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff

namespace KahlerExtension

/-- The real part of a function of one complex variable that is analytic at `x` has Levi form zero
at `x`. -/
theorem leviValue_real_part {h : ℂ → ℂ} {x : ℂ}
    (ha : AnalyticAt ℂ h x) :
    leviValue (fun z => (h z).re) x 1 = 0 := by
  have hc : ContDiffAt ℂ 2 h x := ha.contDiffAt
  have hr : ContDiffAt ℝ 2 h x := hc.restrict_scalars ℝ
  have hu : ContDiffAt ℝ 2 (fun z => (h z).re) x := Complex.reCLM.contDiff.comp_contDiffAt x hr
  obtain ⟨r, hrpos, hrsub⟩ := Metric.mem_nhds_iff.mp ((isOpen_analyticAt ℂ h).mem_nhds ha)
  have hdiff : DifferentiableOn ℂ h (ball x r) := by
    intro z hz
    exact (hrsub hz).differentiableAt.differentiableWithinAt
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, |t| < r := by
    have hh : ∀ᶠ t : ℝ in 𝓝 0, |t| < r := by
      exact continuous_abs.continuousAt.eventually_lt_const (by simpa using hrpos)
    exact eventually_nhdsWithin_of_eventually_nhds hh
  have he : (fun t : ℝ => (circleShift (fun z => (h z).re) (t • (1 : ℂ)) x - (h x).re) / t ^ 2) =ᶠ[𝓝[>] 0] (fun _ => 0) := by
    filter_upwards [hsmall] with t ht
    have hdisc : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • (t • (1 : ℂ)) ∈ ball x r := by
      intro a ha
      change dist (x + a • (t • (1 : ℂ))) x < r
      have hb : ‖a • (t • (1 : ℂ))‖ ≤ |t| := by
        simp only [norm_smul, norm_one, mul_one, Real.norm_eq_abs]
        nlinarith [norm_nonneg a, abs_nonneg t]
      simpa [dist_eq_norm] using lt_of_le_of_lt hb ht
    have hmean := line_holomorphic_mean hdiff x (t • (1 : ℂ)) hdisc
    have hfun : Continuous (fun a : Circle => h (x + (a : ℂ) • (t • (1 : ℂ)))) := by
      have hmap : Continuous (fun a : Circle => x + (a : ℂ) • (t • (1 : ℂ))) := by fun_prop
      apply continuous_iff_continuousAt.mpr
      intro a
      exact (hdiff.continuousOn.continuousAt (isOpen_ball.mem_nhds (hdisc a (by simp)))).comp (x := a) hmap.continuousAt
    have hi := hfun.integrable_of_hasCompactSupport (μ := circleLaw) (HasCompactSupport.of_compactSpace _)
    have hre := Complex.reCLM.integral_comp_comm hi
    rw [hmean] at hre
    have hshift : circleShift (fun z => (h z).re) (t • (1 : ℂ)) x = (h x).re := by
      simpa [circleShift] using hre
    change (circleShift (fun z => (h z).re) (t • (1 : ℂ)) x - (h x).re) / t ^ 2 = 0
    rw [hshift]
    simp
  have ht := (tendsto_circleShift_levi hu (1 : ℂ)).congr' he
  exact tendsto_nhds_unique ht tendsto_const_nhds

end KahlerExtension
