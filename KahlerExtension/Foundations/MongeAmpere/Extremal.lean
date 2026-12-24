module

public import KahlerExtension.Foundations.MongeAmpere.Pointwise
public import KahlerExtension.Foundations.Obstacle.StrictModel
public import KahlerExtension.Foundations.Obstacle.JetConvergence
public import KahlerExtension.Foundations.Obstacle.JetAlmost
public import KahlerExtension.Foundations.Obstacle.EnvelopeScale
public import KahlerExtension.Foundations.Obstacle.AverageBounds
public import KahlerExtension.Foundations.Obstacle.ApproxRange

/-!
# Smooth approximations of the extremal function

The obstacle envelope has a second order expansion almost everywhere. Off
the obstacle the Levi form of the expansion is degenerate, so the full
Monge-Ampere density of the averages tends to zero there.
-/

@[expose] public section

noncomputable section

open Set Matrix Finset Filter Topology MeasureTheory Metric
open scoped ContDiff InnerProductSpace ComplexOrder ComplexConjugate

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ E) {u k : E → ℝ}
  {C c r : ℝ} {x : E} {D L : Set E} {l : E →L[ℝ] ℝ} {P : E →L[ℝ] E →L[ℝ] ℝ}

/-- Smooth tests close to one plus the relative extremal function, with
small Monge-Ampere mass on compact sets outside the obstacle. -/
def HasFullExtremals (μ : Measure E) (e : Fin m → E) (p : E) (r : ℝ) : Prop :=
  ∀ A : Set E, IsCompact A → A ⊆ ball p r →
    ∀ S : Set E, IsCompact S → S ⊆ ball p r →
      ∃ s : ℝ, 0 < s ∧ s < r ∧ A ⊆ ball p s ∧ S ⊆ ball p s ∧
        ∀ F L : Set E, IsCompact F → F ⊆ interior A →
          IsCompact L → L ⊆ closedBall p s \ A →
            ∀ ε : ℝ, 0 < ε → ∃ u : E → ℝ,
              IsUnitLeviTest (closedBall p s) u ∧
              (∀ z ∈ sphere p s, 1 / 2 ≤ u z) ∧
              (∀ z ∈ F, z ∉ tsupport u) ∧
              (∫ z in L, frameMA e u z ∂μ) ≤ ε

omit [MeasurableSpace E] [BorelSpace E] in
/-- The density is controlled by the Levi form in one direction. -/
theorem frameMA_direction (hu : ContDiff ℝ ∞ u) (h0 : ∀ v, 0 ≤ leviValue u x v)
    (hC : ∀ v, leviValue u x v ≤ C * ‖v‖ ^ 2) (v : E) :
    ‖v‖ ^ 2 * frameMA b u x ≤ C ^ (m - 1) * leviValue u x v := by
  have h := det_le_direction (leviMatrix_posSemidef hu b h0)
    (leviMatrix_le hu b.orthonormal hC) (fun j => conj ⟪b j, v⟫_ℂ)
  have hv : ∑ j, conj (conj ⟪b j, v⟫_ℂ) • b j = v := by
    simp only [Complex.conj_conj]
    simpa only [b.repr_apply_apply] using b.sum_repr v
  rw [frame_norm_sq b.orthonormal, frameMatrix_quadratic, hv, (smoothLeviField_spec hu).2.2.1,
    Fintype.card_fin, Complex.ofReal_re, Complex.ofReal_re] at h
  exact h

/-- Let u be continuous, nonnegative and plurisubharmonic on `E`, with centered second differences
bounded above by 2C ‖h‖². At every positive scale its average has Levi form between 0 and C ‖v‖² at
every point. -/
theorem averaged_levi_bounds (hu : Continuous u)
    (hp : IsPSHOn (fun z => (u z : EReal)) univ) (h0 : ∀ z, 0 ≤ u z)
    (hC : 0 < C) (h : HasUpperDifference C u)
    (hk : IsAverageKernel (complexVolume E) 1 k) {d : ℝ} (hd : 0 < d) (x : E) :
    ∀ v, 0 ≤ leviValue (dilatedAverage (complexVolume E) k d u) x v ∧
      leviValue (dilatedAverage (complexVolume E) k d u) x v ≤ C * ‖v‖ ^ 2 :=
  (dilatedAverage_bounds hu hp h0 hC h hk hd x).1

/-- Let u be continuous, nonnegative and plurisubharmonic on `E` with upper second differences
bounded by `C`. Near `x` let u ≤ 1, let u satisfy the comparison property `HasFreeComparison`, and
let u have a second order expansion at `x`. Then the full Monge-Ampere density at `x` of the
averages of u at scale `d` tends to zero as d → 0+. -/
theorem full_density_limit [Nontrivial E]
    (hu : Continuous u)
    (hp : IsPSHOn (fun z => (u z : EReal)) univ) (h0 : ∀ z, 0 ≤ u z)
    (hC : 0 < C) (h : HasUpperDifference C u)
    (hk : IsAverageKernel (complexVolume E) 1 k)
    (hD : D ∈ 𝓝 x) (hU : ∀ z ∈ D, u z ≤ 1)
    (hf : HasFreeComparison D u)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 x,
      |u z - jetModel x c l P z| ≤ ε * ‖z - x‖ ^ 2) :
    Tendsto (fun d : ℝ => frameMA b (dilatedAverage (complexVolume E) k d u) x)
      (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let κ : ℝ := ε / C ^ (m - 1)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hvex : ∃ v : E, leviValue (jetModel x c l P) x v < κ * ‖v‖ ^ 2 := by
    by_contra hn
    push Not at hn
    exact no_strict_model hD hU hf he hκ hn
  obtain ⟨v, hv⟩ := hvex
  have hv0 : v ≠ 0 := by
    intro hv0
    subst v
    simp [leviValue, secondReal] at hv
  have hnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
  have hnear : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      leviValue (dilatedAverage (complexVolume E) k d u) x v < κ * ‖v‖ ^ 2 :=
    (dilatedAverage_levi_limit hu he hk v).eventually (Iio_mem_nhds hv)
  filter_upwards [hnear, self_mem_nhdsWithin] with d hd hd0
  have hdpos : 0 < d := hd0
  have hbnd := averaged_levi_bounds hu hp h0 hC h hk hdpos x
  have hs := dilatedAverage_contDiff hu hk hdpos
  have hden : 0 ≤ frameMA b (dilatedAverage (complexVolume E) k d u) x :=
    (Complex.le_def.mp (leviMatrix_posSemidef hs b (fun w => (hbnd w).1)).det_nonneg).1
  have h1 := frameMA_direction b hs (fun w => (hbnd w).1) (fun w => (hbnd w).2) v
  have h2 : C ^ (m - 1) * leviValue (dilatedAverage (complexVolume E) k d u) x v <
      ε * ‖v‖ ^ 2 := by
    have hpos : 0 < C ^ (m - 1) := by positivity
    have h3 := mul_lt_mul_of_pos_left hd hpos
    have h4 : C ^ (m - 1) * (κ * ‖v‖ ^ 2) = ε * ‖v‖ ^ 2 := by dsimp [κ]; field_simp
    rwa [h4] at h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hden]
  by_contra hn
  have := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hnorm.le
  nlinarith

/-- Let u be continuous, nonnegative and plurisubharmonic on `E` with upper second differences
bounded by `C`. On the open set `D` let u ≤ 1 and let u satisfy the comparison property
`HasFreeComparison`. For every compact subset `L` of `D`, the full Monge-Ampere mass on `L` of the
averages of u at scale `d` tends to zero as d → 0+. -/
theorem tendsto_full_mass [Nontrivial E]
    (hu : Continuous u)
    (hp : IsPSHOn (fun z => (u z : EReal)) univ) (h0 : ∀ z, 0 ≤ u z)
    (hC : 0 < C) (h : HasUpperDifference C u)
    (hk : IsAverageKernel (complexVolume E) 1 k)
    (hD : IsOpen D) (hU : ∀ z ∈ D, u z ≤ 1)
    (hf : HasFreeComparison D u) (hL : IsCompact L) (hLD : L ⊆ D) :
    Tendsto (fun d : ℝ =>
      ∫ z in L, frameMA b (dilatedAverage (complexVolume E) k d u) z ∂complexVolume E)
      (𝓝[>] 0) (𝓝 0) := by
  let μ := complexVolume E
  let F : ℝ → E → ℝ := fun d z => frameMA b (dilatedAverage μ k d u) z
  have hmeas : ∀ᶠ d in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F d) (μ.restrict L) := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact (frameMA_continuous (dilatedAverage_contDiff hu hk hd) b).aestronglyMeasurable
  obtain ⟨a, ha⟩ := exists_norm_eq (E := E) (c := 1) zero_le_one
  have hdom : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂μ.restrict L, ‖F d z‖ ≤ C ^ (m - 1) * C := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    filter_upwards [] with z
    have hbnd := averaged_levi_bounds hu hp h0 hC h hk hd z
    have hs := dilatedAverage_contDiff hu hk hd
    have hden : 0 ≤ F d z :=
      (Complex.le_def.mp (leviMatrix_posSemidef hs b (fun w => (hbnd w).1)).det_nonneg).1
    have h1 := frameMA_direction b hs (fun w => (hbnd w).1) (fun w => (hbnd w).2) a
    have h2 := (hbnd a).2
    rw [ha] at h1 h2
    simp only [one_pow, one_mul, mul_one] at h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg hden]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hbound : Integrable (fun _ : E => C ^ (m - 1) * C) (μ.restrict L) :=
    integrableOn_const hL.measure_ne_top
  have hpoint : ∀ᵐ z ∂μ.restrict L, Tendsto (fun d => F d z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae (ae_jet_of_upper_difference hu hp h0 hC h),
      ae_restrict_mem hL.measurableSet] with z hz hzL
    obtain ⟨c, l, P, he⟩ := hz
    exact full_density_limit b hu hp h0 hC h hk (hD.mem_nhds (hLD hzL)) hU hf he
  have hh := tendsto_integral_filter_of_dominated_convergence (fun _ : E => C ^ (m - 1) * C)
    hmeas hdom hbound hpoint
  simpa [F, μ] using hh

/-- Extremal tests exist in every positive dimension. -/
theorem hasFullExtremals [Nontrivial E] (p : E) (hr : 0 < r) :
    HasFullExtremals (complexVolume E) b p r := by
  intro A hA hAr S hS hSr
  obtain ⟨s, hs, hsr, hAs, hSs, henv⟩ := exists_inner_envelope hr hA hAr hS hSr
  refine ⟨s, hs, hsr, hAs, hSs, ?_⟩
  intro F L hF hFA hL hLA ε hε
  obtain ⟨C, hC, u, hu, hp, hdif, h0, h1, hbd, hzero, hfree⟩ := henv F hF hFA
  obtain ⟨ρ, K, hρ, hK⟩ := kernel_family (complexVolume E) (R := 1) (by norm_num)
  let k := K 0
  have hk : IsAverageKernel (complexVolume E) 1 k := by
    obtain ⟨hρ0, hk0, hkc, hks, hkn, hki, hkrot⟩ := (hK 0).2
    exact ⟨by norm_num, hk0, hkc, hks.trans (closedBall_subset_closedBall (hK 0).1), hkn, hki, hkrot⟩
  let D : Set E := ball p r \ A
  have hD : IsOpen D := isOpen_ball.sdiff hA.isClosed
  have hLD : L ⊆ D := fun z hz => ⟨closedBall_subset_ball hsr (hLA hz).1, (hLA hz).2⟩
  have hU : ∀ z ∈ D, u z ≤ 1 := fun z hz => h1 z (ball_subset_closedBall hz.1)
  have hfree' : HasFreeComparison D u := by
    intro x ρ hρ hball q hq hqp hqb hqs
    exact hfree x ρ hρ (hball.trans (fun z hz => hz.2)) q hq hqp hqb hqs
  have hmass := tendsto_full_mass b hu hp h0 hC hdif hk hD hU hfree' hL hLD
  have hsmall : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      (∫ z in L, frameMA b (dilatedAverage (complexVolume E) k d u) z ∂complexVolume E) < ε :=
    hmass.eventually (Iio_mem_nhds hε)
  have htest := dilatedAverage_test hu hp h0 h1 hsr hbd hF hzero hk
  obtain ⟨d, hdtest, hdmass⟩ := (htest.and hsmall).exists
  exact ⟨dilatedAverage (complexVolume E) k d u, hdtest.1, hdtest.2.1, hdtest.2.2, hdmass.le⟩

end KahlerExtension
