module

public import KahlerExtension.Extension.PrescribedSection.SmoothedMass
public import KahlerExtension.Foundations.AffineSection.Restriction
public import KahlerExtension.Foundations.AffineSection.PullTest
public import KahlerExtension.Extension.PrescribedSection.MixedLimit
public import KahlerExtension.Foundations.MongeAmpere.RadialCut

/-!
# Uniform mixed mass on an interior-centered plane

Combine the diagonal bound of Lemma 7.1 with the smooth
mixed estimate needed for the planar case of Lemma 3.3.
The restricted smooth forms converge on the original domain.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {x : E} {A : E → E →L[ℂ] E}
  {D U : Set E} {r R : ℝ} [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [ν.IsAddHaarMeasure]

/-- Let the form be continuous and nonnegative on the open set `D`, with coefficients integrable
on `U ∩ D` and with the extension by zero closed on the open set `U`. Let the closed balls about x
of radius 6 R and 3 r lie in `U` and in `D`, where 0 < r ≤ R. On every linear section through x,
the restricted form has bounded mixed mass along each orthonormal pair (v, w), on the ball of
radius s / 2 for tests on the ball of radius s, for 0 < s ≤ R. -/
theorem anchor_mixed_mass
    (hi : ∀ a b : E, IntegrableOn (fun z => realTwoForm (A z) a b) (U ∩ D) μ)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      ∀ a b c, exteriorTest μ D A f a b c = 0)
    (hU : IsOpen U) (hD : IsOpen D) (hA : ContinuousOn A D)
    (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v)
    (hr : 0 < r) (hrR : r ≤ R)
    (hx : closedBall x (6 * R) ⊆ U) (hxD : closedBall x (3 * r) ⊆ D)
    (ν : Measure S) [ν.IsAddHaarMeasure] (L : S →ₗᵢ[ℂ] E)
    {v w : S} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫_ℂ = 0)
    {s : ℝ} (hs : 0 < s) (hsR : s ≤ R) :
    HasBoundedMixedMass ν (sectionMap x L ⁻¹' D) (closedBall (0 : S) s)
      (closedBall (0 : S) (s / 2)) (sectionForm x L A) v w := by
  have hR : 0 < R := hr.trans_le hrR
  let N : Set E := ball x (3 * R)
  have hNU : N ⊆ U := by
    intro y hy
    apply hx
    have hy' : dist y x < 3 * R := hy
    simp only [mem_closedBall]
    linarith
  have hNball : ∀ y ∈ N, closedBall y r ⊆ U := by
    intro y hy z hz
    apply hx
    have hy' : dist y x < 3 * R := hy
    have hz' : dist z y ≤ r := hz
    have htri := dist_triangle z y x
    simp only [mem_closedBall]
    linarith
  obtain ⟨P, ρ, K, hP, hlim⟩ := exists_closed_approximations hi h hU hD hA hp hr hNball
  obtain ⟨θ, hθ, hθc, hθs, hθrange, hθone, hθder⟩ :=
    radial_cutoff (0 : S) (a := s / 2) (r := s) (by linarith) (by linarith)
  let N' : Set S := sectionMap x L ⁻¹' N
  have hN' : IsOpen N' := isOpen_ball.preimage (sectionMap_isometry x L).continuous
  have hmap (z : S) : dist (sectionMap x L z) x = ‖z‖ := by
    simp [sectionMap]
  have hθN : tsupport θ ⊆ N' := by
    intro z hz
    have hh := hθs hz
    simp only [mem_ball, dist_zero_right] at hh
    change dist (sectionMap x L z) x < 3 * R
    rw [hmap]
    linarith
  have hθS : tsupport θ ⊆ closedBall (0 : S) s := hθs.trans ball_subset_closedBall
  let B : ℕ → S → S →L[ℂ] S := fun n => sectionForm x L (P n)
  have hB (n : ℕ) : ContDiffOn ℝ 1 (B n) N' ∧ IsClassicallyClosed N' (B n) ∧
      ∀ z v, 0 ≤ formValue (B n z) v := by
    have hd : ContDiffOn ℝ 1 (P n) N := ((hP n).1.of_le (by simp)).contDiffOn
    refine ⟨sectionForm_contDiffOn hd x L, (hP n).2.1.section isOpen_ball hd x L, ?_⟩
    intro z v
    rw [show formValue (B n z) v = formValue (P n (sectionMap x L z)) (L v) by
      exact sectionForm_apply x L (P n) z v]
    exact (hP n).2.2.1 _ _
  have hconv (z : S) (hz : z ∈ closedBall (0 : S) (s / 2) ∩ sectionMap x L ⁻¹' D) (v w : S) :
      Tendsto (fun n => realTwoForm (B n z) v w) atTop
        (𝓝 (realTwoForm (sectionForm x L A z) v w)) := by
    have hzN : sectionMap x L z ∈ N := by
      change dist (sectionMap x L z) x < 3 * R
      rw [hmap]
      have hh : ‖z‖ ≤ s / 2 := by simpa [mem_closedBall, dist_zero_right] using hz.1
      linarith
    simpa only [B, realTwoForm_section] using hlim (sectionMap x L z) ⟨hNU hzN, hz.2⟩ (L v) (L w)
  have hp' (n : ℕ) : Continuous (P n) ∧ (∀ z v, 0 ≤ formValue (P n z) v) ∧
      ρ n ≤ r ∧ IsAverageKernel μ (ρ n) (K n) ∧
      ∀ z v, formValue (P n z) v = slide μ (localDiagonal U D A v) (K n) z :=
    ⟨(hP n).1.continuous, (hP n).2.2⟩
  have hθbig : tsupport θ ⊆ closedBall (0 : S) (2 * R) := by
    apply hθS.trans
    exact closedBall_subset_closedBall (by linarith)
  have hbd := smoothed_slice_bound hi h hU hD hA hp hr hrR hx hxD ν L hv hw hθc hθbig hp'
  apply mixed_mass_limit (μ := ν) hN' (isClosed_closedBall.measurableSet.inter
    (hD.preimage (sectionMap_isometry x L).continuous).measurableSet)
      (hθ.of_le (by simp)) hθc hθN hθS (fun z => (hθrange z).1) hθone hv hw hvw B hB hconv
  exact hbd

end KahlerExtension
