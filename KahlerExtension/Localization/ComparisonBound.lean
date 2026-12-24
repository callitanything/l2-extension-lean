module

public import KahlerExtension.Localization.ShiftPotential
public import KahlerExtension.Localization.LevelBound
public import KahlerExtension.Localization.TestLower
public import KahlerExtension.Localization.TestUpper
public import KahlerExtension.Localization.SmoothComparison
public import KahlerExtension.Foundations.MongeAmpere.CompareTest

/-!
# A lower bound from any smooth capacity test

The compact error in this smooth version of (4.3) is chosen before
regularization. The fifth power comes from the positive cube test
and the two factors in the mixed comparison.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {w : E → ℝ} {a b : E} {s : ℝ} {u : E → ℝ} {μ : Measure E}
  [μ.IsAddHaarMeasure] {p : E} {r : ℝ} {q β : E → ℝ} {t δ d : ℝ} {L V : Set E}

/-- Smooth comparison on the ball of radius s < r. Let q be C² with nonnegative Levi form and δ
q ≤ 1/4 on the r-ball, u and w bounded smooth plurisubharmonic tests on the closed s-ball with
u ≥ 1/2 on its sphere, and β ≥ 0 a C² function with compact support in the open s-ball. Suppose
that u = 0 and q > 7t/2 on an open subset V of the s-ball, that the Monge–Ampère density of w has
integral at least d over V, and that the compact set L contains the points of the s-ball with
q ≥ 5t/2 and β ≤ 1/2. Then (δ t / 2)⁵ d is at most twice the integral of β times the density of u
plus the integral of that density over L. -/
theorem comparison_bound
    (ht : 0 < t) (hδ : 0 < δ) (hs : 0 < s) (hsr : s < r)
    (hq : ∀ z ∈ ball p r, ContDiffAt ℝ 2 q z)
    (hl : ∀ z ∈ ball p r, ∀ v, 0 ≤ leviValue q z v)
    (hupper : ∀ z ∈ ball p r, δ * q z ≤ 1 / 4)
    (hu : IsUnitLeviTest (closedBall p s) u)
    (hus : ∀ z ∈ sphere p s, 1 / 2 ≤ u z)
    (hβ : ContDiff ℝ 2 β) (hβc : HasCompactSupport β) (hβS : tsupport β ⊆ ball p s)
    (hβ0 : ∀ z, 0 ≤ β z)
    (hL : IsCompact L) (hLs : L ⊆ closedBall p s)
    (hLq : ∀ z ∈ ball p s, 5 * t / 2 ≤ q z → β z ≤ 1 / 2 → z ∈ L)
    (hV : IsOpen V) (hVs : V ⊆ ball p s)
    (hlow : ∀ z ∈ V, 7 * t / 2 < q z ∧ u z = 0)
    (hw : IsUnitLeviTest (closedBall p s) w)
    (hd : d ≤ ∫ z in V, planeMongeAmpere w a b z ∂μ) :
    (δ * (t / 2)) ^ 5 * d ≤
      2 * (∫ z, β z * planeMongeAmpere u a b z ∂μ) +
        ∫ z in L, planeMongeAmpere u a b z ∂μ := by
  obtain ⟨g, hg, hgeq, hlev⟩ := comparison_shift hs hsr hq hl hu hw hδ t
  have hqu : ∀ z ∈ closedBall p s, δ * q z ≤ 1 / 4 :=
    fun z hz => hupper z (closedBall_subset_ball hsr hz)
  obtain ⟨hneg, hlevel, hlevelupper⟩ := comparison_levels hu hw ht hδ hqu hus hgeq
  obtain ⟨f, hf, hfc, hfs, hf0, hfeq, hfder⟩ := comparison_test hg hneg
  have hfs' : tsupport f ⊆ closedBall p s := hfs.trans ball_subset_closedBall
  have hVs' : V ⊆ closedBall p s := hVs.trans ball_subset_closedBall
  let c : ℝ := δ * (t / 2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hfv : ∀ z ∈ V, c ^ 3 ≤ f z := by
    intro z hz
    rw [hfeq z (hVs hz)]
    exact hlevel z (hVs' hz) (hlow z hz).1 (hlow z hz).2
  have hlower := weighted_mass_lower (μ := μ) hw (isCompact_closedBall p s)
    hf hfc hfs' hf0 hV.measurableSet hVs' hfv a b
  have hcompare := smooth_ma_comparison (μ := μ) hu hw hf hfc hf0 hfs' hg hc hfder hlev a b
  have hfupper : ∀ z ∈ ball p s, f z ≤ 1 ∧ (0 < f z → β z ≤ 1 / 2 → z ∈ L) := by
    intro z hz
    rw [hfeq z hz]
    exact ⟨(hlevelupper z (ball_subset_closedBall hz)).1,
      fun hp hb => hLq z hz ((hlevelupper z (ball_subset_closedBall hz)).2 hp) hb⟩
  have hupper' := weighted_mass_upper (μ := μ) hu hf hfc hfs hβ hβc hβS hβ0 hL hLs hfupper a b
  have h1 := mul_le_mul_of_nonneg_left hd (pow_nonneg hc 3)
  have h2 := mul_le_mul_of_nonneg_left hlower (pow_nonneg hc 2)
  have he : c ^ 2 * (c ^ 3 * d) = (δ * (t / 2)) ^ 5 * d := by dsimp [c]; ring
  rw [← he]
  nlinarith

end KahlerExtension
