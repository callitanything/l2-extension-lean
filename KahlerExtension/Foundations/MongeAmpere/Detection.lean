module

public import KahlerExtension.Foundations.MongeAmpere.Comparison
public import KahlerExtension.Foundations.MongeAmpere.Extremal
public import KahlerExtension.Foundations.MongeAmpere.CompareTest
public import KahlerExtension.Foundations.Plurisubharmonic.GrowthScale
public import KahlerExtension.Foundations.Pluripolar.DeepPoles

/-!
# Detection of nonpluripolar compact sets

A compact set on which the Monge-Ampere mass of all smooth tests is
arbitrarily small is pluripolar. A global plurisubharmonic function with
poles on the set is built from extremal tests on large balls.
-/

@[expose] public section

noncomputable section

open Set Matrix Finset Filter Topology MeasureTheory Metric
open scoped ContDiff InnerProductSpace ComplexOrder ComplexConjugate ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {m : ℕ} {e : Fin m → E} {u w : E → ℝ} {d r s R H : ℝ} {p : E} {F S V : Set E}

/-- For every compact set K in the ball of radius `r` about `p` that is not pluripolar there is a
number d > 0 such that, for all 0 < s < r and every open set V with K ⊆ V ⊆ `ball p s`, some test w
in the sense of `IsUnitLeviTest (closedBall p s)` has integral of the Monge-Ampere density
`frameMA e w` over V at least d. This is the analogue of `DetectsNonpolarCompacts` for a frame of
any length. -/
def DetectsFullCompacts (μ : Measure E) (e : Fin m → E) (p : E) (r : ℝ) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ ball p r → ¬ IsPluripolar K →
    ∃ d : ℝ, 0 < d ∧ ∀ s : ℝ, 0 < s → s < r →
      ∀ V : Set E, IsOpen V → K ⊆ V → V ⊆ ball p s →
        ∃ w : E → ℝ, IsUnitLeviTest (closedBall p s) w ∧ d ≤ ∫ z in V, frameMA e w z ∂μ

/-- The tests of a compact set have arbitrarily small mass on neighborhoods. -/
def HasSmallFullTests (μ : Measure E) (e : Fin m → E) (p : E) (r : ℝ) (F : Set E) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ s : ℝ, 0 < s ∧ s < r ∧ ∃ V : Set E, IsOpen V ∧
    F ⊆ V ∧ V ⊆ ball p s ∧
    ∀ w : E → ℝ, IsUnitLeviTest (closedBall p s) w → (∫ z in V, frameMA e w z ∂μ) < d

/-- The Monge-Ampere density of a smooth function on a frame is integrable on every subset of a
compact set. -/
theorem frameMA_integrableOn (hu : ContDiff ℝ ∞ u) (hS : IsCompact S) (hV : V ⊆ S) :
    IntegrableOn (frameMA e u) V μ :=
  ((frameMA_continuous hu e).continuousOn.integrableOn_compact hS).mono_set hV

/-- For `r` > 1 there is a smooth plurisubharmonic test with values in [0, 1] on the closed ball of
radius `r` about `p` whose Monge-Ampere mass on the ball of radius 1 about `p` is positive. -/
theorem quadratic_test (p : E) (hr : 1 < r) (b : OrthonormalBasis (Fin m) ℂ E) :
    ∃ w : E → ℝ, IsUnitLeviTest (closedBall p r) w ∧ 0 < ∫ z in ball p 1, frameMA b w z ∂μ := by
  let c : ℝ := (r ^ 2)⁻¹
  let w : E → ℝ := fun z => c * ‖z - p‖ ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hq : ContDiff ℝ ∞ (fun z : E => ‖z - p‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℂ
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul hq
  have hl (z v : E) : leviValue w z v = c * ‖v‖ ^ 2 := by
    rw [show w = fun z => c * ‖z - p‖ ^ 2 from rfl,
      leviValue_const_mul c (hq.of_le (by simp)).contDiffAt, leviValue_norm_sub_sq]
  have hunit : IsUnitLeviTest (closedBall p r) w := by
    refine ⟨hw, ?_⟩
    intro z hz
    have hz' : ‖z - p‖ ≤ r := by simpa [dist_eq_norm] using hz
    refine ⟨⟨mul_nonneg hc.le (sq_nonneg _), ?_⟩, ?_⟩
    · have hr0 : 0 < r := by linarith
      have hsq : ‖z - p‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (z-p)]
      dsimp [w, c]
      rw [inv_mul_eq_div, div_le_one (by positivity : 0 < r ^ 2)]
      exact hsq
    · intro v
      rw [hl]
      positivity
  have hpos (z : E) : 0 < frameMA b w z := by
    have h1 : (leviMatrix b w z - (c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
      · apply IsHermitian.sub (frameMatrix_isHermitian _ _)
        ext i j
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      · rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
          frameMatrix_quadratic, frame_norm_sq b.orthonormal, smul_eq_mul,
          (smoothLeviField_spec hw).2.2.1, hl]
        simp
    have h2 : (leviMatrix b w z).PosDef := by
      have h3 : ((c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosDef :=
        PosDef.one.smul (by simpa using hc)
      have h4 := h3.add_posSemidef h1
      simpa using h4
    exact (Complex.lt_def.mp h2.det_pos).1
  refine ⟨w, hunit, ?_⟩
  have hi : IntegrableOn (frameMA b w) (ball p 1) μ :=
    frameMA_integrableOn hw (isCompact_closedBall p 1) ball_subset_closedBall
  apply (integral_pos_iff_support_of_nonneg (fun z => (hpos z).le) hi).2
  have hsupport : Function.support (frameMA b w) = univ := by
    ext z
    simp [Function.mem_support, ne_of_gt (hpos z)]
  rw [hsupport, Measure.restrict_apply_univ]
  exact isOpen_ball.measure_pos μ ⟨p, mem_ball_self (by norm_num)⟩

/-- Let `F` be compact with arbitrarily small tested masses in the ball of radius `r`, and let
r < R < H. For every d > 0 there are a radius `s` between `R` and `H` and a test u on the closed
ball of radius `s` that vanishes on `F`, is at least 1/2 on the sphere of radius `s`, and has
Monge-Ampere mass less than `d` on the closed ball. The existence of extremal tests at radius `H` is
a hypothesis. -/
theorem small_total_test [Nontrivial E]
    (hF : IsCompact F) (hR : 0 < R) (hr : r < R) (hH : R < H)
    (hext : HasFullExtremals μ e p H) (hsmall : HasSmallFullTests μ e p r F) (hd : 0 < d) :
    ∃ s : ℝ, R < s ∧ s < H ∧ ∃ u : E → ℝ,
      IsUnitLeviTest (closedBall p s) u ∧ (∀ z ∈ sphere p s, 1 / 2 ≤ u z) ∧
      (∀ z ∈ F, u z = 0) ∧ (∫ z in closedBall p s, frameMA e u z ∂μ) < d := by
  obtain ⟨a, ha⟩ := exists_norm_eq (E := E) (c := 1) zero_le_one
  obtain ⟨s₀, hs₀, hs₀r, V, hV, hFV, hVs, hsmallV⟩ := hsmall (d / 2) (by positivity)
  obtain ⟨O, hO, hFO, hOV, hOc⟩ := exists_open_between_and_isCompact_closure hF hV hFV
  let A : Set E := closure O
  have hFA : F ⊆ interior A := hFO.trans (hO.subset_interior_iff.mpr subset_closure)
  have hAV : A ⊆ V := hOV
  have hAH : A ⊆ ball p H := hAV.trans (hVs.trans (ball_subset_ball (by linarith)))
  obtain ⟨s, hs, hsH, hAs, hRs, he⟩ := hext A hOc hAH (closedBall p R)
    (isCompact_closedBall p R) (closedBall_subset_ball hH)
  have hRs' : R < s := by
    have hpR : p + (R : ℂ) • a ∈ closedBall p R := by
      simp [mem_closedBall, dist_eq_norm, norm_smul, ha, Real.norm_eq_abs, abs_of_pos hR]
    have hh := hRs hpR
    simpa [mem_ball, dist_eq_norm, norm_smul, ha, Real.norm_eq_abs, abs_of_pos hR] using hh
  let L : Set E := closedBall p s \ V
  have hLc : IsCompact L := (isCompact_closedBall p s).diff hV
  have hLA : L ⊆ closedBall p s \ A := fun z hz => ⟨hz.1, fun hh => hz.2 (hAV hh)⟩
  obtain ⟨u, hu, hus, huF, huL⟩ := he F L hF hFA hLc hLA (d / 2) (by positivity)
  have hVsub : V ⊆ closedBall p s :=
    hVs.trans ((ball_subset_ball (by linarith : s₀ ≤ s)).trans ball_subset_closedBall)
  have husmall : IsUnitLeviTest (closedBall p s₀) u :=
    ⟨hu.1, fun z hz => hu.2 z ((closedBall_subset_closedBall (by linarith : s₀ ≤ s)) hz)⟩
  have hVmass := hsmallV u husmall
  have hi : IntegrableOn (frameMA e u) (closedBall p s) μ :=
    frameMA_integrableOn hu.1 (isCompact_closedBall p s) (subset_refl _)
  have hsplit := integral_add_compl (μ := μ.restrict (closedBall p s)) hV.measurableSet hi
  have heq1 : (μ.restrict (closedBall p s)).restrict V = μ.restrict V := by
    rw [Measure.restrict_restrict hV.measurableSet, inter_eq_left.mpr hVsub]
  have heq2 : (μ.restrict (closedBall p s)).restrict Vᶜ = μ.restrict L := by
    rw [Measure.restrict_restrict hV.measurableSet.compl]
    congr 1
    ext z
    simp [L, and_comm]
  rw [heq1, heq2] at hsplit
  refine ⟨s, hRs', hsH, u, hu, hus, fun z hz => image_eq_zero_of_notMem_tsupport (huF z hz), ?_⟩
  linarith

/-- Let u and w be tests on the closed ball of radius `s` > 1 about `p`, with u ≥ 1/2 on the sphere.
If the total mass of u is less than (1/8)^(m+3) times the mass of w on the unit ball about `p`, then
u exceeds 1/8 at some point of the closed unit ball about `p`. -/
theorem large_inner_value (hs : 1 < s)
    (hu : IsUnitLeviTest (closedBall p s) u) (hw : IsUnitLeviTest (closedBall p s) w)
    (hus : ∀ z ∈ sphere p s, 1 / 2 ≤ u z)
    (hsmall : (∫ z in closedBall p s, frameMA e u z ∂μ) <
      (1 / 8 : ℝ) ^ (m + 3) * ∫ z in ball p 1, frameMA e w z ∂μ) :
    ∃ x ∈ closedBall p 1, 1 / 8 < u x := by
  by_contra hn
  push Not at hn
  let g : E → ℝ := fun z => (1 / 4 : ℝ) + (1 / 8 : ℝ) * w z + (-1 : ℝ) * u z
  have hu2 : ContDiff ℝ 2 u := hu.1.of_le (by simp)
  have hw2 : ContDiff ℝ 2 w := hw.1.of_le (by simp)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.add (contDiff_const.mul hw.1)).add (contDiff_const.mul hu.1)
  have hneg (z : E) (hz : z ∈ sphere p s) : g z < 0 := by
    have huval := hus z hz
    have hwval := (hw.2 z (sphere_subset_closedBall hz)).1.2
    dsimp [g]
    linarith
  obtain ⟨f, hf, hfc, hfS, hf0, hfeq, hfg⟩ := comparison_test (hg.of_le (by simp)) hneg
  have hfs : tsupport f ⊆ closedBall p s := hfS.trans ball_subset_closedBall
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hle (z : E) (hz : z ∈ ball p s) : f z ≤ 1 := by
    rw [hfeq z hz]
    have huval := (hu.2 z (ball_subset_closedBall hz)).1
    have hwval := (hw.2 z (ball_subset_closedBall hz)).1
    have hg0 : g z ≤ 1 := by dsimp [g]; linarith [huval.1, hwval.2]
    have hm : max (g z) 0 ≤ 1 := max_le hg0 (by norm_num)
    have hn0 : 0 ≤ max (g z) 0 := le_max_right _ _
    exact pow_le_one₀ hn0 hm
  have hmin (z : E) (hz : z ∈ ball p 1) : (1 / 8 : ℝ) ^ 3 ≤ f z := by
    have hzs : z ∈ ball p s := (ball_subset_ball (by linarith : (1 : ℝ) ≤ s)) hz
    have huz := hn z (ball_subset_closedBall hz)
    have hwz := (hw.2 z (ball_subset_closedBall hzs)).1.1
    have hgz : (1 / 8 : ℝ) ≤ g z := by dsimp [g]; linarith
    rw [hfeq z hzs]
    dsimp [positiveCube]
    rw [max_eq_left (by linarith : 0 ≤ g z)]
    exact pow_le_pow_left₀ (by norm_num) hgz 3
  have hi {v : E → ℝ} (hv : ContDiff ℝ ∞ v) : Integrable (fun z => f z * frameMA e v z) μ :=
    weight_integrable hf.continuous hfc (subset_univ _) (frameMA_continuous hv e).continuousOn
  have hsub1 : ball p 1 ⊆ closedBall p s :=
    (ball_subset_ball (by linarith : (1 : ℝ) ≤ s)).trans ball_subset_closedBall
  have hlow : (1 / 8 : ℝ) ^ 3 * (∫ z in ball p 1, frameMA e w z ∂μ) ≤
      ∫ z, f z * frameMA e w z ∂μ := by
    rw [← integral_const_mul, ← integral_indicator isOpen_ball.measurableSet]
    apply integral_mono _ (hi hw.1)
    · intro z
      by_cases hz : z ∈ ball p 1
      · simp only [indicator_of_mem hz]
        exact mul_le_mul_of_nonneg_right (hmin z hz) (hw.frameMA_nonneg e (hsub1 hz))
      · simp only [indicator_of_notMem hz]
        by_cases hzS : z ∈ closedBall p s
        · exact mul_nonneg (hf0 z) (hw.frameMA_nonneg e hzS)
        · simp [image_eq_zero_of_notMem_tsupport (fun h => hzS (hfs h))]
    · exact (integrable_indicator_iff isOpen_ball.measurableSet).mpr
        ((frameMA_integrableOn hw.1 (isCompact_closedBall p s) hsub1).const_mul _)
  have hupper : ∫ z, f z * frameMA e u z ∂μ ≤ ∫ z in closedBall p s, frameMA e u z ∂μ := by
    rw [← integral_indicator isClosed_closedBall.measurableSet]
    apply integral_mono (hi hu.1)
    · exact (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
        (frameMA_integrableOn hu.1 (isCompact_closedBall p s) (subset_refl _))
    · intro z
      by_cases hz : z ∈ closedBall p s
      · simp only [indicator_of_mem hz]
        by_cases hzb : z ∈ ball p s
        · exact mul_le_of_le_one_left (hu.frameMA_nonneg e hz) (hle z hzb)
        · rw [image_eq_zero_of_notMem_tsupport (fun h => hzb (hfS h)), zero_mul]
          exact hu.frameMA_nonneg e hz
      · simp only [indicator_of_notMem hz]
        simp [image_eq_zero_of_notMem_tsupport (fun h => hz (hfs h))]
  have hlev (z : E) (_hz : z ∈ closedBall p s) (v : E) :
      (1 / 8 : ℝ) * leviValue w z v ≤ leviValue g z v + leviValue u z v := by
    have h₁ := leviValue_add (p := z) (u := fun z => (1 / 4 : ℝ) + (1 / 8 : ℝ) * w z)
      (v := fun z => (-1 : ℝ) * u z) ((contDiff_const.add (contDiff_const.mul hw2)).contDiffAt)
      (contDiff_const.mul hu2).contDiffAt v
    have h₂ := leviValue_add (p := z) (u := fun _ : E => (1 / 4 : ℝ))
      (v := fun z => (1 / 8 : ℝ) * w z)
      (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : E => (1 / 4 : ℝ)) z)
      (contDiff_const.mul hw2).contDiffAt v
    have h₃ := leviValue_const_mul (p := z) (1 / 8 : ℝ) hw2.contDiffAt v
    have h₄ := leviValue_const_mul (p := z) (-1 : ℝ) hu2.contDiffAt v
    change leviValue g z v = _ at h₁
    rw [h₂, leviValue_const, h₃, h₄] at h₁
    linarith
  have hcomp := frameMA_comparison (μ := μ) (c := (1 / 8 : ℝ)) hu hw hf1 hfc hf0 hfs hg
    (by norm_num) hfg hlev e
  have hmul := mul_le_mul_of_nonneg_left hlow (show 0 ≤ (1 / 8 : ℝ) ^ m by positivity)
  rw [← mul_assoc, ← pow_add] at hmul
  linarith

/-- Let `F` be compact with arbitrarily small tested masses in the ball of radius `r` about `p`. For
every `R` > 1 with r < R there is a test on the closed ball of radius `R` that vanishes on `F` and
exceeds 1/8 at some point of the closed unit ball about `p`. The existence of extremal tests at
every positive radius is a hypothesis. -/
theorem large_ball_test [Nontrivial E] {b : OrthonormalBasis (Fin m) ℂ E}
    (hF : IsCompact F) (hR : 1 < R) (hr : r < R)
    (hext : ∀ H : ℝ, 0 < H → HasFullExtremals μ b p H) (hsmall : HasSmallFullTests μ b p r F) :
    ∃ u : E → ℝ, IsUnitLeviTest (closedBall p R) u ∧
      (∀ z ∈ F, u z = 0) ∧ ∃ x ∈ closedBall p 1, 1 / 8 < u x := by
  have hR0 : 0 < R := by linarith
  obtain ⟨w, hw, hpos⟩ := quadratic_test (μ := μ) p (r := 2 * R) (by linarith) b
  have hd : 0 < (1 / 8 : ℝ) ^ (m + 3) * ∫ z in ball p 1, frameMA b w z ∂μ := by positivity
  obtain ⟨s, hRs, hsH, u, hu, hus, huF, humass⟩ :=
    small_total_test (μ := μ) hF hR0 hr (by linarith : R < 2 * R)
      (hext (2 * R) (by positivity)) hsmall hd
  have hws : IsUnitLeviTest (closedBall p s) w :=
    ⟨hw.1, fun z hz => hw.2 z ((closedBall_subset_closedBall hsH.le) hz)⟩
  have hlarge := large_inner_value (μ := μ) (by linarith : 1 < s) hu hws hus humass
  exact ⟨u, ⟨hu.1, fun z hz => hu.2 z ((closedBall_subset_closedBall hRs.le) hz)⟩, huF, hlarge⟩

/-- Let `F` be a compact subset of the ball of radius `r` about `p` whose tests have arbitrarily
small Monge-Ampere mass on neighborhoods, as in `HasSmallFullTests`. If the extremal tests
`HasFullExtremals` exist on the balls of every positive radius about `p`, then `F` is pluripolar.
The existence of extremal tests is a hypothesis. -/
theorem isPluripolar_of_small_tests [Nontrivial E] {b : OrthonormalBasis (Fin m) ℂ E}
    (hF : IsCompact F) (hFr : F ⊆ ball p r)
    (hext : ∀ H : ℝ, 0 < H → HasFullExtremals μ b p H) (hsmall : HasSmallFullTests μ b p r F) :
    IsPluripolar F := by
  have hstep (n : ℕ) : ∃ g : E → ℝ, IsPSHOn (fun z => (g z : EReal)) univ ∧
      (∀ z ∈ ball p 8, g z ≤ 0) ∧
      (∀ z ∈ ball (0 : E) (n : ℝ), g z ≤ 0) ∧
      (∀ z ∈ F, g z ≤ -(1 / 8)) ∧
      ∃ x ∈ closedBall p 1, -((1 / 2 : ℝ) ^ n) ≤ g x := by
    let H : ℝ := max 8 (max r ((n : ℝ) + ‖p‖))
    have h8 : 8 ≤ H := le_max_left _ _
    have hH : 1 ≤ H := by linarith
    have hrH : r ≤ H := le_trans (le_max_left _ _) (le_max_right _ _)
    have hnH : (n : ℝ) + ‖p‖ ≤ H := le_trans (le_max_right _ _) (le_max_right _ _)
    obtain ⟨R, hR, hrR, hscale⟩ := exists_growth_scale p r (H := H) hH
      (d := (1 / 2 : ℝ) ^ n) (by positivity)
    obtain ⟨u, hu, huF, hlarge⟩ := large_ball_test (μ := μ) hF hR hrR hext hsmall
    obtain ⟨g, hg, hgb, hx⟩ := hscale u hu hlarge
    refine ⟨g, hg, ?_, ?_, ?_, hx⟩
    · intro z hz
      exact (hgb z ((closedBall_subset_closedBall h8) (ball_subset_closedBall hz))).1
    · intro z hz
      have hz' : ‖z‖ < (n : ℝ) := by simpa [mem_ball, dist_zero_right] using hz
      have hzH : z ∈ closedBall p H := by
        change dist z p ≤ H
        have hh := dist_triangle z (0 : E) p
        simp only [dist_zero_right, dist_zero_left] at hh
        linarith
      exact (hgb z hzH).1
    · intro z hz
      have hzH : z ∈ closedBall p H :=
        (closedBall_subset_closedBall hrH) (ball_subset_closedBall (hFr hz))
      exact (hgb z hzH).2 (huF z hz)
  choose G hG using hstep
  exact isPluripolar_of_negative_series (fun n => (hG n).1) (fun n => (hG n).2.1)
    (fun n => (hG n).2.2.1) (fun n => (hG n).2.2.2.1) (fun n => (hG n).2.2.2.2)

/-- On a nontrivial space, for every orthonormal basis `b`, every ball `ball p r` and every additive
Haar measure μ, nonpluripolar compact sets are detected by smooth tests in the sense of
`DetectsFullCompacts`: for a nonpluripolar compact set K in `ball p r` there is d > 0 such that for
all s < r and all open V with K ⊆ V ⊆ `ball p s` some unit Levi test on the closed ball of radius s
has Monge-Ampere mass at least d on V. The bound d does not depend on s and V. -/
theorem detectsFullCompacts [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : OrthonormalBasis (Fin m) ℂ E) (p : E) (r : ℝ) : DetectsFullCompacts μ b p r := by
  intro F hF hFr hn
  by_contra hsmall
  push Not at hsmall
  apply hn
  refine isPluripolar_of_small_tests (μ := complexVolume E) (b := b) hF hFr
    (fun H hH => hasFullExtremals b p hH) ?_
  let c := Measure.addHaarScalarFactor (complexVolume E) μ
  have hc : complexVolume E = c • μ := Measure.isAddLeftInvariant_eq_smul _ _
  intro d hd
  obtain ⟨s, hs, hsr, V, hV, hFV, hVs, h⟩ := hsmall (d / ((c : ℝ) + 1)) (by positivity)
  refine ⟨s, hs, hsr, V, hV, hFV, hVs, fun w hw => ?_⟩
  have h1 := h w hw
  rw [hc, Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have hpos : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  rw [lt_div_iff₀ hpos] at h1
  have h0 : 0 ≤ ∫ z in V, frameMA b w z ∂μ :=
    setIntegral_nonneg hV.measurableSet fun z hz =>
      hw.frameMA_nonneg b ((hVs.trans ball_subset_closedBall) hz)
  linarith

end KahlerExtension
