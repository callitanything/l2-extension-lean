module

public import KahlerExtension.Extension.PrescribedSection.InnerDecay
public import KahlerExtension.Localization.TestLower
public import KahlerExtension.Foundations.MongeAmpere.RadialCut

/-!
# Polarity on a plane with bounded mixed mass

For the planar part of Lemma 3.3, first choose a cutoff of the domain
for which the weighted mass is small for all tests. The support of this
cutoff lies in the domain, so its complement contains a neighborhood of
the missing compact set. The detection test is applied on this neighborhood.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E} {T : E → E →L[ℂ] E} {a b : E} {s : ℝ}
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : E}

/-- Let T be nonnegative on the open set `D` with smooth cutoffs, and let 0 < s ≤ 1. Suppose that
the closed ball about p of radius s / 2 lies in `D` up to a null set, that T has bounded mixed
mass on it along the orthonormal pair (a, b) for tests on the ball of radius s, and that the
capacity test `DetectsNonpolarCompacts` holds on the ball of radius 2 s. Then the part of the
closed ball of radius s / 8 outside `D` is pluripolar. -/
theorem polar_core_of_mixed_mass
    (hD : IsOpen D) (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (T z) v)
    (hcut : HasSmoothCutoffs D T)
    (hs : 0 < s) (hs1 : s ≤ 1) (hz : μ (closedBall p (s / 2) \ D) = 0)
    (hm : HasBoundedMixedMass μ D (closedBall p s) (closedBall p (s / 2)) T a b)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hdet : DetectsNonpolarCompacts μ a b p (2 * s)) :
    IsPluripolar (closedBall p (s / 8) \ D) := by
  classical
  by_contra hn
  let K := closedBall p (s / 8) \ D
  have hK : IsCompact K := (isCompact_closedBall p (s / 8)).diff hD
  have hKb : K ⊆ ball p (2 * s) := by
    intro z hz
    exact (closedBall_subset_ball (by linarith : s / 8 < 2 * s)) hz.1
  obtain ⟨d, hd, hdetect⟩ := hdet K hK hKb hn
  obtain ⟨θ, hθ, hθc, hθs, hθb, hθone, _⟩ :=
    radial_cutoff p (show 0 < s / 4 by positivity) (show s / 4 < s / 3 by linarith)
  obtain ⟨γ, hγ, hγc, hγs, hγb, hγone, _⟩ :=
    radial_cutoff p (show 0 < s / 3 by positivity) (show s / 3 < s / 2 by linarith)
  have ht : tsupport θ ⊆ closedBall p (s / 2) :=
    hθs.trans ((ball_subset_ball (by linarith : s / 3 ≤ s / 2)).trans ball_subset_closedBall)
  have hgt : tsupport γ ⊆ closedBall p (s / 2) := hγs.trans ball_subset_closedBall
  have h1 : ∀ z ∈ tsupport θ, γ z = 1 := by
    intro z hz
    exact hγone (ball_subset_closedBall (hθs hz))
  obtain ⟨η, hη, hplateau⟩ := hcut
  have hl (x : E) (hx : x ∈ D) : ∀ᶠ n in atTop, η n x = 1 := by
    have hh := hplateau {x} isCompact_singleton (singleton_subset_iff.mpr hx)
    filter_upwards [hh] with n hn
    exact hn x (mem_singleton x)
  have hsmall := inner_ma_decay (isCompact_closedBall p (s / 2))
    (closedBall_subset_closedBall (by linarith : s / 2 ≤ s)) hz hp hs1 hm ha hb hab
    (hθ.of_le (by simp)) hθc ht hθb (hγ.of_le (by simp)) hγc hgt hγb h1 hη hl hd
  obtain ⟨n, hn⟩ := hsmall.exists
  let V := ball p (s / 4) \ tsupport (η n)
  have hV : IsOpen V := isOpen_ball.sdiff (isClosed_tsupport _)
  have hKV : K ⊆ V := by
    intro z hz
    refine ⟨(closedBall_subset_ball (by linarith : s / 8 < s / 4)) hz.1, ?_⟩
    intro hmem
    exact hz.2 ((hη n).2.2.1 hmem)
  have hVs : V ⊆ ball p s := fun z hz => ball_subset_ball (by linarith : s / 4 ≤ s) hz.1
  obtain ⟨u, hu, hmass⟩ := hdetect s hs (by linarith) V hV hKV hVs
  let f : E → ℝ := fun z => (θ z * (1 - η n z)) ^ 2
  have hf : ContDiff ℝ 2 f := (hθ.of_le (by simp) |>.mul
    (contDiff_const.sub ((hη n).1.of_le (by simp)))).pow 2
  have hfc : HasCompactSupport f := by
    change HasCompactSupport ((θ * (1 - η n)) ^ 2)
    rw [pow_two]
    have hg : HasCompactSupport (θ * (1 - η n)) := hθc.mul_right
    exact hg.mul_right
  have hfs : tsupport f ⊆ closedBall p s := by
    have hh : tsupport f ⊆ tsupport θ := by
      change tsupport ((θ * (1 - η n)) ^ 2) ⊆ tsupport θ
      rw [pow_two]
      exact tsupport_mul_subset_left.trans tsupport_mul_subset_left
    exact hh.trans (ht.trans (closedBall_subset_closedBall (by linarith)))
  have hV' : V ⊆ closedBall p s := hVs.trans ball_subset_closedBall
  have hfV (z : E) (hz : z ∈ V) : (1 : ℝ) ≤ f z := by
    have hθz : θ z = 1 := hθone (ball_subset_closedBall hz.1)
    have hηz : η n z = 0 := image_eq_zero_of_notMem_tsupport hz.2
    simp [f, hθz, hηz]
  have hlow := weighted_mass_lower (μ := μ) hu (isCompact_closedBall p s) hf hfc hfs
    (fun z => sq_nonneg _) hV.measurableSet hV' hfV a b
  have hless := hn u hu
  dsimp [f] at hlow
  linarith

end KahlerExtension
