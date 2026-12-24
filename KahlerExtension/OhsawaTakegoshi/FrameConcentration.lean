module

public import KahlerExtension.OhsawaTakegoshi.NormalFrame
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Concentration of a fixed extension on an inner set

For the regular unit hyperplane case of Lemma 2.3. High powers of the
disc factor concentrate the mass of a fixed holomorphic extension on the
section. The constant is not sharp.
-/

public section

noncomputable section

open Set MeasureTheory Metric Module Topology
open scoped ContDiff ENNReal NNReal ComplexConjugate

namespace KahlerExtension

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] [MeasurableSpace S] [BorelSpace S]

/-- A nonsharp constant leaving room in the concentration bound. -/
@[expose] def regularHyperplaneConstant : ℝ≥0 := 16 * Real.pi.toNNReal

/-- The Gaussian majorant of the powers of the disc factor in the normal variable. -/
theorem lintegral_normal_gaussian {b : ℝ} (hb : 0 < b) :
    ∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (-b * ‖z‖ ^ 2)) ∂(complexVolume ℂ) =
      ENNReal.ofReal (Real.pi / b) := by
  let : InnerProductSpace ℝ ℂ := InnerProductSpace.rclikeToReal ℂ ℂ
  have hd : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hi : ∫ z : ℂ, Real.exp (-b * ‖z‖ ^ 2) ∂(complexVolume ℂ) = Real.pi / b := by
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) hb
    rw [hd] at h
    norm_num at h
    simpa [complexVolume] using h
  have hint : Integrable (fun z : ℂ => Real.exp (-b * ‖z‖ ^ 2)) (complexVolume ℂ) := by
    by_contra h
    rw [integral_undef h] at hi
    exact (div_pos Real.pi_pos hb).ne hi
  rw [← hi, ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le)]

/-- Near a compact subset K of an open set, a continuous function G decreases by a small amount
only: G(x) ≤ G(y) + ε for x in K and y near x. Nearby points stay in the open set. -/
theorem exists_uniform_radius {E : Type*} [NormedAddCommGroup E] {D K : Set E}
    (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    {G : E → ℝ} (hG : ContinuousOn G D) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x ∈ K, ∀ y, dist x y < δ → y ∈ D ∧ G x ≤ G y + ε := by
  obtain ⟨r, hr, hrD⟩ := hK.exists_thickening_subset_open hD hKD
  have hu := hK.uniformContinuousAt_of_continuousAt G
    (fun x hx => hG.continuousAt (hD.mem_nhds (hKD hx))) (dist_mem_uniformity hε)
  obtain ⟨s, hs, hsu⟩ := mem_uniformity_dist.mp hu
  refine ⟨min 1 (min r s), by positivity, min_le_left _ _, fun x hx y hxy => ⟨hrD ?_, ?_⟩⟩
  · rw [mem_thickening_iff]
    exact ⟨x, hx, by
      rw [dist_comm]
      exact hxy.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  · have h : dist (G x) (G y) < ε :=
      hsu (hxy.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hx
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]

/-- Split the power mass at normal distance δ. The near part is at most a Gaussian
times a mass on the section, and the far part decays geometrically. No regularity
of the boundary of V or of the section is used. -/
theorem IsNormalFrame.powerMass_split {D V : Set E} {a : E} {L : S →ₗᵢ[ℂ] E}
    {p : E →L[ℂ] S} {l : E →L[ℂ] ℂ} {n : E} (hfr : IsNormalFrame L p l n)
    (hvol : MeasurePreserving (fun z : S × ℂ => sectionMap a L z.1 + z.2 • n)
      ((complexVolume S).prod (complexVolume ℂ)) (complexVolume E))
    (hVm : MeasurableSet V) (hVD : V ⊆ D)
    (hm : ∀ x ∈ D, 3 / 4 ≤ discFactor (normalCoord a l) x) {u : E → ℝ} {F : E → ℂ}
    {M ε δ : ℝ} (hM : ∀ x ∈ V, ‖F x‖ ^ 2 * Real.exp (-u x) ≤ M) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hnear : ∀ x ∈ V, ∀ y, dist x y < δ → y ∈ D ∧
      ‖F x‖ ^ 2 * Real.exp (-u x) ≤ ‖F y‖ ^ 2 * Real.exp (-u y) + ε) {m : ℕ} (hm0 : 0 < m) :
    powerMass (complexVolume E) V (normalCoord a l) u m F ≤
      (weightedIntegral (complexVolume S) (sectionMap a L ⁻¹' D) (F ∘ sectionMap a L)
          (fun y => (u (sectionMap a L y) : EReal)) +
        ENNReal.ofReal ε * complexVolume S ((fun x => p (x - a)) '' V)) *
          ENNReal.ofReal (Real.pi / (m / 4)) +
      ENNReal.ofReal (M * (1 - δ ^ 2 / 4) ^ m) * complexVolume E V := by
  classical
  let X : Set S := sectionMap a L ⁻¹' D
  let Y : Set S := toMeasurable (complexVolume S) ((fun x => p (x - a)) '' V)
  let G : E → ℝ := fun x => ‖F x‖ ^ 2 * Real.exp (-u x)
  let Φ : S × ℂ → E := fun z => sectionMap a L z.1 + z.2 • n
  let g : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-((m : ℝ) / 4) * ‖z‖ ^ 2))
  let c : ℝ≥0∞ := ENNReal.ofReal (M * (1 - δ ^ 2 / 4) ^ m)
  let h : S → ℝ≥0∞ := fun y => X.indicator (fun y => ENNReal.ofReal (G (sectionMap a L y))) y +
    Y.indicator (fun _ => ENNReal.ofReal ε) y
  have hG0 : ∀ x, 0 ≤ G x := fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hΦ : Measurable Φ := hvol.measurable
  have hgm : Measurable g := by fun_prop
  have hg : ∫⁻ z, g z ∂(complexVolume ℂ) = ENNReal.ofReal (Real.pi / (m / 4)) :=
    lintegral_normal_gaussian (by positivity)
  have hpt : ∀ z : S × ℂ,
      V.indicator (fun x => ENNReal.ofReal (G x * discFactor (normalCoord a l) x ^ m)) (Φ z) ≤
        h z.1 * g z.2 + (Φ ⁻¹' V).indicator (fun _ => c) z := by
    rintro ⟨y, z⟩
    by_cases hx : Φ (y, z) ∈ V
    · have hw : normalCoord a l (Φ (y, z)) = z / 2 := by
        change l (a + L y + z • n - a) = z / 2
        have he : a + L y + z • n - a = L y + z • n := by abel
        rw [he, map_add, map_smul, hfr.2.2.2.1, hfr.2.2.2.2.2.1, smul_eq_mul]
        ring
      have hp : p (Φ (y, z) - a) = y := by
        change p (a + L y + z • n - a) = y
        have he : a + L y + z • n - a = L y + z • n := by abel
        rw [he, map_add, map_smul, hfr.2.2.1, hfr.2.2.2.2.1, smul_zero, add_zero]
      have hdisc : discFactor (normalCoord a l) (Φ (y, z)) = 1 - ‖z‖ ^ 2 / 4 := by
        rw [discFactor, hw, norm_div]
        norm_num
        ring
      have hpos : 0 ≤ 1 - ‖z‖ ^ 2 / 4 := by
        have := hm _ (hVD hx)
        rw [hdisc] at this
        linarith
      rw [indicator_of_mem hx, hdisc]
      by_cases hz : ‖z‖ < δ
      · have hd : dist (Φ (y, z)) (sectionMap a L y) < δ := by
          simpa [Φ, dist_eq_norm, norm_smul, hfr.1] using hz
        obtain ⟨hyD, hyG⟩ := hnear _ hx _ hd
        have hyX : y ∈ X := hyD
        have hyY : y ∈ Y := subset_toMeasurable _ _ ⟨_, hx, hp⟩
        have hh : h y = ENNReal.ofReal (G (sectionMap a L y) + ε) := by
          simp only [h, indicator_of_mem hyX, indicator_of_mem hyY]
          rw [ENNReal.ofReal_add (hG0 _) hε]
        refine le_add_right ?_
        change _ ≤ h y * ENNReal.ofReal _
        rw [hh, ← ENNReal.ofReal_mul (add_nonneg (hG0 _) hε)]
        apply ENNReal.ofReal_le_ofReal
        have he : (1 - ‖z‖ ^ 2 / 4) ^ m ≤ Real.exp (-((m : ℝ) / 4) * ‖z‖ ^ 2) := by
          have h1 : 1 - ‖z‖ ^ 2 / 4 ≤ Real.exp (-(‖z‖ ^ 2 / 4)) := by
            linarith [Real.add_one_le_exp (-(‖z‖ ^ 2 / 4))]
          calc
            _ ≤ Real.exp (-(‖z‖ ^ 2 / 4)) ^ m := pow_le_pow_left₀ hpos h1 m
            _ = _ := by
              rw [← Real.exp_natCast_mul]
              congr 1
              ring
        exact mul_le_mul hyG he (pow_nonneg hpos m) (add_nonneg (hG0 _) hε)
      · refine le_add_left ?_
        rw [indicator_of_mem (show (y, z) ∈ Φ ⁻¹' V from hx)]
        apply ENNReal.ofReal_le_ofReal
        have h1 : 1 - ‖z‖ ^ 2 / 4 ≤ 1 - δ ^ 2 / 4 := by nlinarith [not_lt.mp hz]
        exact mul_le_mul (hM _ hx) (pow_le_pow_left₀ hpos h1 m) (pow_nonneg hpos m)
          ((hG0 _).trans (hM _ hx))
    · rw [indicator_of_notMem hx]
      exact zero_le
  have hX : ∫⁻ y, X.indicator (fun y => ENNReal.ofReal (G (sectionMap a L y))) y
      ∂(complexVolume S) ≤ weightedIntegral (complexVolume S) X (F ∘ sectionMap a L)
        (fun y => (u (sectionMap a L y) : EReal)) := by
    refine (lintegral_indicator_le _ _).trans (le_of_eq ?_)
    simp only [weightedIntegral, weightedDensity_coe, Function.comp_apply, G]
  have hYm : MeasurableSet Y := measurableSet_toMeasurable _ _
  have hY : ∫⁻ y, Y.indicator (fun _ => ENNReal.ofReal ε) y ∂(complexVolume S) =
      ENNReal.ofReal ε * complexVolume S ((fun x => p (x - a)) '' V) := by
    rw [lintegral_indicator_const hYm, measure_toMeasurable]
  have hh : ∫⁻ y, h y ∂(complexVolume S) ≤
      weightedIntegral (complexVolume S) X (F ∘ sectionMap a L)
          (fun y => (u (sectionMap a L y) : EReal)) +
        ENNReal.ofReal ε * complexVolume S ((fun x => p (x - a)) '' V) := by
    simp only [h]
    rw [lintegral_add_right _ (measurable_const.indicator hYm), hY]
    exact add_le_add_left hX _
  have hprod : ∫⁻ z, h z.1 * g z.2 ∂((complexVolume S).prod (complexVolume ℂ)) ≤
      (∫⁻ y, h y ∂(complexVolume S)) * ENNReal.ofReal (Real.pi / (m / 4)) := by
    refine (lintegral_prod_le _).trans (le_of_eq ?_)
    simp only
    simp_rw [lintegral_const_mul _ hgm, hg]
    exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
  have hfar : ∫⁻ z, (Φ ⁻¹' V).indicator (fun _ => c) z
      ∂((complexVolume S).prod (complexVolume ℂ)) = c * complexVolume E V := by
    rw [lintegral_indicator_const (hΦ hVm), hvol.measure_preimage hVm.nullMeasurableSet]
  calc
    powerMass (complexVolume E) V (normalCoord a l) u m F =
        ∫⁻ x, V.indicator (fun x => ENNReal.ofReal (G x * discFactor (normalCoord a l) x ^ m)) x
          ∂(Measure.map Φ ((complexVolume S).prod (complexVolume ℂ))) := by
      rw [hvol.map_eq, lintegral_indicator hVm]
      rfl
    _ ≤ ∫⁻ z, V.indicator
          (fun x => ENNReal.ofReal (G x * discFactor (normalCoord a l) x ^ m)) (Φ z)
          ∂((complexVolume S).prod (complexVolume ℂ)) := lintegral_map_le _ hΦ.aemeasurable
    _ ≤ ∫⁻ z, h z.1 * g z.2 + (Φ ⁻¹' V).indicator (fun _ => c) z
          ∂((complexVolume S).prod (complexVolume ℂ)) := lintegral_mono hpt
    _ = ∫⁻ z, h z.1 * g z.2 ∂((complexVolume S).prod (complexVolume ℂ)) +
          c * complexVolume E V := by
      rw [lintegral_add_right _ (measurable_const.indicator (hΦ hVm)), hfar]
    _ ≤ _ := add_le_add_left (hprod.trans (mul_le_mul_left hh _)) _

/-- Concentrate a fixed seed on a compactly contained inner set.
The right hand side integrates over the larger open section. -/
theorem IsNormalFrame.exists_concentration {D : Set E} {a : E} {L : S →ₗᵢ[ℂ] E}
    {p : E →L[ℂ] S} {l : E →L[ℂ] ℂ} {n : E} (hfr : IsNormalFrame L p l n)
    (hvol : MeasurePreserving (fun z : S × ℂ => sectionMap a L z.1 + z.2 • n)
      ((complexVolume S).prod (complexVolume ℂ)) (complexVolume E))
    (hD : IsRegularStrictSublevel D)
    (hm : ∀ x ∈ D, 3 / 4 ≤ discFactor (normalCoord a l) x)
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    {F : E → ℂ} (hF : DifferentiableOn ℂ F D)
    {f : S → ℂ} (hFf : EqOn (F ∘ sectionMap a L) f (sectionMap a L ⁻¹' D))
    (hpos : 0 < weightedIntegral (complexVolume S) (sectionMap a L ⁻¹' D) f
      (fun y => (u (sectionMap a L y) : EReal)))
    (hfin : weightedIntegral (complexVolume S) (sectionMap a L ⁻¹' D) f
      (fun y => (u (sectionMap a L y) : EReal)) < ⊤)
    {V : Set E} (hV : IsRegularStrictSublevel V) (hVD : closure V ⊆ D) :
    ∃ m : ℕ, ((m : ℝ≥0∞) + 1) * powerMass (complexVolume E) V (normalCoord a l) u m F ≤
      (regularHyperplaneConstant : ℝ≥0∞) *
        weightedIntegral (complexVolume S) (sectionMap a L ⁻¹' D) f
        (fun y => (u (sectionMap a L y) : EReal)) := by
  let G : E → ℝ := fun x => ‖F x‖ ^ 2 * Real.exp (-u x)
  let A : ℝ≥0∞ := weightedIntegral (complexVolume S) (sectionMap a L ⁻¹' D) f
    (fun y => (u (sectionMap a L y) : EReal))
  have hA : weightedIntegral (complexVolume S) (sectionMap a L ⁻¹' D) (F ∘ sectionMap a L)
      (fun y => (u (sectionMap a L y) : EReal)) = A := by
    have hι : Continuous (sectionMap a L) := continuous_const.add L.continuous
    exact setLIntegral_congr_fun (hD.isOpen.preimage hι).measurableSet fun y hy => by
      simp only [hFf hy]
  obtain ⟨α, hα, hAα⟩ : ∃ α : ℝ, 0 < α ∧ A = ENNReal.ofReal α :=
    ⟨A.toReal, ENNReal.toReal_pos hpos.ne' hfin.ne, (ENNReal.ofReal_toReal hfin.ne).symm⟩
  have hG : ContinuousOn G D :=
    (hF.continuousOn.norm.pow 2).mul (Real.continuous_exp.comp hu.continuous.neg).continuousOn
  obtain ⟨M, hM⟩ := (hV.1.image_of_continuousOn (hG.mono hVD)).bddAbove
  have hMV : ∀ x ∈ V, G x ≤ M := fun x hx => hM ⟨x, subset_closure hx, rfl⟩
  have hY : complexVolume S ((fun x => p (x - a)) '' V) ≠ ⊤ := by
    have hc : Continuous fun x => p (x - a) := by fun_prop
    exact ((measure_mono (image_mono subset_closure)).trans_lt
      (hV.1.image hc).measure_lt_top).ne
  have hvolV : complexVolume E V ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hV.1.measure_lt_top).ne
  obtain ⟨ε, hε, hεY⟩ := ENNReal.exists_nnreal_pos_mul_lt hY
    (ENNReal.ofReal_pos.mpr (half_pos hα)).ne'
  obtain ⟨δ, hδ, hδ1, hnear⟩ := exists_uniform_radius hD.isOpen hV.1 hVD hG
    (show (0 : ℝ) < ε from hε)
  have hq0 : 0 ≤ 1 - δ ^ 2 / 4 := by nlinarith
  have hq1 : 1 - δ ^ 2 / 4 < 1 := by nlinarith [sq_pos_of_pos hδ]
  have hlim : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 1) * (M * (1 - δ ^ 2 / 4) ^ m) *
      (complexVolume E V).toReal) Filter.atTop (𝓝 0) := by
    have h := (((tendsto_self_mul_const_pow_of_lt_one hq0 hq1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)).const_mul M).mul_const
        (complexVolume E V).toReal
    simp only [add_zero, mul_zero, zero_mul] at h
    refine h.congr fun m => ?_
    ring
  obtain ⟨m, htail, hm1⟩ := ((hlim.eventually_lt_const
    (show 0 < 4 * Real.pi * α by positivity)).and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨m, ?_⟩
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmc : (m : ℝ≥0∞) + 1 = ENNReal.ofReal ((m : ℝ) + 1) := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have hcost : (regularHyperplaneConstant : ℝ≥0∞) = ENNReal.ofReal (16 * Real.pi) := by
    rw [ENNReal.ofReal_mul (by norm_num)]
    simp [regularHyperplaneConstant, ENNReal.ofReal]
  have hsplit := hfr.powerMass_split hvol hV.isOpen.measurableSet (subset_closure.trans hVD) hm
    hMV ε.2 hδ (fun x hx => hnear x (subset_closure hx)) hm1
  rw [hA] at hsplit
  have hmass : A + ENNReal.ofReal (ε : ℝ) * complexVolume S ((fun x => p (x - a)) '' V) ≤
      ENNReal.ofReal (α + α / 2) := by
    rw [ENNReal.ofReal_add hα.le (half_pos hα).le, ENNReal.ofReal_coe_nnreal, hAα]
    exact add_le_add_right hεY.le _
  have hgauss : ((m : ℝ) + 1) * (Real.pi / (m / 4)) ≤ 8 * Real.pi := by
    rw [div_div_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have hfar : ENNReal.ofReal ((m : ℝ) + 1) *
      (ENNReal.ofReal (M * (1 - δ ^ 2 / 4) ^ m) * complexVolume E V) ≤
        ENNReal.ofReal (4 * Real.pi * α) := by
    rw [← ENNReal.ofReal_toReal hvolV, ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal htail.le
  change _ ≤ _ * A
  rw [hmc, hcost, hAα, ← ENNReal.ofReal_mul (by positivity)]
  calc
    _ ≤ ENNReal.ofReal ((m : ℝ) + 1) * (ENNReal.ofReal (α + α / 2) *
          ENNReal.ofReal (Real.pi / (m / 4)) +
        ENNReal.ofReal (M * (1 - δ ^ 2 / 4) ^ m) * complexVolume E V) := by
      gcongr
      exact hsplit.trans (add_le_add_left (mul_le_mul_left hmass _) _)
    _ ≤ ENNReal.ofReal ((α + α / 2) * (8 * Real.pi)) + ENNReal.ofReal (4 * Real.pi * α) := by
      rw [mul_add]
      refine add_le_add ?_ hfar
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_le_mul_of_nonneg_left hgauss (show 0 ≤ α + α / 2 by positivity)]
    _ = ENNReal.ofReal (16 * Real.pi * α) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end KahlerExtension
