module

public import KahlerExtension.Foundations.Averages.KernelMass
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Averages with radial kernels

For Theorem 1.2(b). Averaging kernels that depend only on the norm reproduce functions
with the mean value property. Averages of an integrable function converge to it in
$L^1$ when the radii of the kernels tend to zero.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

section Kernels

variable {μ : Measure E} [μ.IsAddHaarMeasure]

/-- An averaging kernel whose values depend only on the norm. -/
def IsRadialKernel (μ : Measure E) (r : ℝ) (k : E → ℝ) : Prop :=
  IsAverageKernel μ r k ∧ ∀ y z : E, ‖y‖ = ‖z‖ → k y = k z

/-- For every `r > 0` there is an averaging kernel supported in the closed ball of radius `r`
whose values depend only on the norm. -/
theorem exists_radial_kernel (μ : Measure E) [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) :
    ∃ k : E → ℝ, IsRadialKernel μ r k := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let b := ContDiffBumpBase.ofInnerProductSpace E
  let f : E → ℝ := fun y => b.toFun 2 ((2 / r) • y)
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    have hb : ContDiffAt ℝ ∞ (Function.uncurry b.toFun) (2, (2 / r) • y) :=
      b.smooth.contDiffAt (prod_mem_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)) univ_mem)
    change ContDiffAt ℝ ∞ ((Function.uncurry b.toFun) ∘ fun z : E => ((2 : ℝ), (2 / r) • z)) y
    exact hb.comp y ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (2 : ℝ)) y).prodMk
      (contDiffAt_const.smul contDiffAt_id))
  have hrad : ∀ y z : E, ‖y‖ = ‖z‖ → f y = f z := by
    intro y z hyz
    change Real.smoothTransition ((2 - ‖(2 / r : ℝ) • y‖) / (2 - 1)) =
      Real.smoothTransition ((2 - ‖(2 / r : ℝ) • z‖) / (2 - 1))
    simp [norm_smul, hyz]
  have hsub : tsupport f ⊆ closedBall (0 : E) r := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hy' : (2 / r : ℝ) • y ∈ Function.support (b.toFun 2) := hy
    rw [b.support 2 (by norm_num), mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at hy'
    rw [mem_closedBall, dist_zero_right]
    nlinarith [div_mul_cancel₀ (2 : ℝ) (ne_of_gt hr)]
  have hcomp : HasCompactSupport f :=
    (isCompact_closedBall (0 : E) r).of_isClosed_subset (isClosed_tsupport f) hsub
  have hnon : 0 ≤ f := fun y => (b.mem_Icc 2 _).1
  have hf0 : f 0 = 1 := b.eq_one 2 (by norm_num) _ (by simp)
  have hp : 0 < ∫ y, f y ∂μ :=
    hf.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcomp hnon
      (by rw [hf0]; norm_num)
  refine ⟨fun y => (∫ y, f y ∂μ)⁻¹ * f y, ⟨hr, contDiff_const.mul hf, hcomp.mul_left,
    tsupport_mul_subset_right.trans hsub,
    fun y => mul_nonneg (inv_nonneg.mpr hp.le) (hnon y), ?_, ?_⟩, ?_⟩
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ (ne_of_gt hp)
  · intro a ha y
    dsimp only
    rw [hrad (a • y) y (by rw [norm_smul, ha, one_mul])]
  · intro y z hyz
    dsimp only
    rw [hrad y z hyz]

/-- For every `R > 0` there is a sequence of radial averaging kernels with radii at most `R` that
tend to zero. -/
theorem radial_family (μ : Measure E) [μ.IsAddHaarMeasure] {R : ℝ} (hR : 0 < R) :
    ∃ ρ : ℕ → ℝ, ∃ K : ℕ → E → ℝ, Tendsto ρ atTop (𝓝 0) ∧
      ∀ n, ρ n ≤ R ∧ IsRadialKernel μ (ρ n) (K n) := by
  let ρ : ℕ → ℝ := fun n => min R (((n : ℝ) + 1)⁻¹)
  have hr (n : ℕ) : 0 < ρ n := by dsimp [ρ]; positivity
  have hlim : Tendsto ρ atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (hr n).le) (fun n => min_le_right _ _)
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose K hK using fun n => exists_radial_kernel μ (hr n)
  exact ⟨ρ, K, hlim, fun n => ⟨min_le_left _ _, hK n⟩⟩

variable {k : E → ℝ} {f g : E → ℝ} {r : ℝ} {x : E}

omit [FiniteDimensional ℂ E] [μ.IsAddHaarMeasure] in
/-- For `f` locally integrable and `k` an averaging kernel, the integrand `z ↦ f z * k (x - z)` of
the average at `x` is integrable. -/
theorem slide_integrable (hk : IsAverageKernel μ r k) (hf : LocallyIntegrable f μ) (x : E) :
    Integrable (fun z => f z * k (x - z)) μ :=
  hk.2.2.1.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hf hk.2.1.continuous x

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- If the kernel is supported in the closed ball of radius `r` about the origin, then the average
at `x` depends only on the values of the function on `closedBall x r`. -/
theorem slide_congr (hs : tsupport k ⊆ closedBall (0 : E) r) (h : EqOn f g (closedBall x r)) :
    slide μ f k x = slide μ g k x := by
  unfold slide
  congr 1
  funext z
  by_cases hz : z ∈ closedBall x r
  · rw [h hz]
  · have : k (x - z) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hh
      apply hz
      simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hs hh
    simp [this]

omit [FiniteDimensional ℂ E] [μ.IsAddHaarMeasure] in
/-- The average of a difference of locally integrable functions is the difference of the
averages. -/
theorem slide_sub (hk : IsAverageKernel μ r k) (hf : LocallyIntegrable f μ)
    (hg : LocallyIntegrable g μ) (x : E) :
    slide μ (fun z => f z - g z) k x = slide μ f k x - slide μ g k x := by
  unfold slide
  rw [← integral_sub (slide_integrable hk hf x) (slide_integrable hk hg x)]
  simp only [sub_mul]

omit [FiniteDimensional ℂ E] [μ.IsAddHaarMeasure] in
/-- The average of a sum of locally integrable functions is the sum of the averages. -/
theorem slide_add (hk : IsAverageKernel μ r k) (hf : LocallyIntegrable f μ)
    (hg : LocallyIntegrable g μ) (x : E) :
    slide μ (fun z => f z + g z) k x = slide μ f k x + slide μ g k x := by
  unfold slide
  rw [← integral_add (slide_integrable hk hf x) (slide_integrable hk hg x)]
  simp only [add_mul]

/-- The average of a constant function is the constant. -/
theorem slide_const (hk : IsAverageKernel μ r k) (c : ℝ) (x : E) :
    slide μ (fun _ => c) k x = c := by
  unfold slide
  rw [integral_const_mul, integral_sub_left_eq_self k μ x, hk.2.2.2.2.2.1, mul_one]

/-- The mean value property for a radial kernel. -/
theorem IsRadialKernel.slide_eq (hk : IsRadialKernel μ r k) (hu : by
      letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
      exact InnerProductSpace.HarmonicOnNhd f (closedBall x r)) :
    slide μ f k x = f x := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨⟨hr, hkC, hkc, hks, hk0, hki, -⟩, hrad⟩ := hk
  rcases subsingleton_or_nontrivial E with hE | hE
  · unfold slide
    have h1 : (fun z => f z * k (x - z)) = fun z => f x * k z := by
      funext z
      rw [Subsingleton.elim z x, Subsingleton.elim (x - x) x]
    rw [h1, integral_const_mul, hki, mul_one]
  have hz0 : ∀ y : E, r < ‖y‖ → k y = 0 := by
    intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hh
    have := hks hh
    rw [mem_closedBall_zero_iff] at this
    linarith
  have h1 : slide μ f k x = ∫ y, f (x + y) * k y ∂μ := by
    unfold slide
    rw [← integral_add_left_eq_self _ x]
    congr 1
    funext y
    rw [hrad (x - (x + y)) y (by simp)]
  have hcont : ContinuousOn (fun y => f (x + y)) (closedBall 0 r) := by
    apply (InnerProductSpace.HarmonicOnNhd.contDiffOn hu).continuousOn.comp (by fun_prop)
    intro y hy
    simpa [mem_closedBall, dist_eq_norm] using hy
  have hint : Integrable (fun y => f (x + y) * k y) μ := by
    have h2 : IntegrableOn (fun y => f (x + y) * k y) (closedBall 0 r) μ :=
      (hcont.mul hkC.continuous.continuousOn).integrableOn_compact (isCompact_closedBall _ _)
    apply h2.integrable_of_forall_notMem_eq_zero
    intro y hy
    rw [hz0 y (by simpa using hy), mul_zero]
  rw [h1, TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint]
  have hkint := hkC.continuous.integrable_of_hasCompactSupport (μ := μ) hkc
  have h3 := TauCeti.integral_eq_integral_Ioi_integral_toSphere (μ := μ) k hkint
  rw [hki] at h3
  refine Eq.trans ?_ (mul_one (f x))
  refine Eq.trans ?_ (congrArg (fun c => f x * c) h3.symm)
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs0 : (0 : ℝ) < s := hs
  dsimp only
  have hn (θ : sphere (0 : E) 1) : ‖s • (θ : E)‖ = s := by
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs0.le]
  by_cases hsr : s ≤ r
  · obtain ⟨θ₀⟩ : Nonempty (sphere (0 : E) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    have hc (θ : sphere (0 : E) 1) : k (s • (θ : E)) = k (s • (θ₀ : E)) :=
      hrad _ _ (by rw [hn, hn])
    have hm := InnerProductSpace.HarmonicOnNhd.integral_toSphere_eq (μ := μ) (x₀ := x) (R := s)
      (fun y hy => hu y (closedBall_subset_closedBall hsr hy)) hs0.le
    simp only [hc]
    rw [integral_mul_const, hm, integral_const]
    simp only [smul_eq_mul]
    ring
  · have hc (θ : sphere (0 : E) 1) : k (s • (θ : E)) = 0 :=
      hz0 _ (by rw [hn]; exact not_le.1 hsr)
    simp [hc]

end Kernels

section Approx

variable {μ : Measure E} [μ.IsAddHaarMeasure] {k f : E → ℝ} {r : ℝ}

/-- Averaging contracts the integral norm. -/
theorem integral_abs_slide_le (hk : IsAverageKernel μ r k) (hf : Integrable f μ) :
    ∫ z, |slide μ f k z| ∂μ ≤ ∫ z, |f z| ∂μ := by
  have h := hk.mass hf.abs
  rw [← h.2]
  apply integral_mono (hk.mass hf).1.abs h.1
  intro z
  dsimp only
  unfold slide
  refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
  congr 1
  funext y
  rw [abs_mul, abs_of_nonneg (hk.2.2.2.2.1 _)]

/-- Averages at shrinking radii converge in the integral norm. -/
theorem tendsto_integral_abs_slide_sub {ρ : ℕ → ℝ} {K : ℕ → E → ℝ}
    (hr : Tendsto ρ atTop (𝓝 0)) (hK : ∀ n, IsAverageKernel μ (ρ n) (K n))
    (hf : Integrable f μ) :
    Tendsto (fun n => ∫ z, |slide μ f (K n) z - f z| ∂μ) atTop (𝓝 0) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hgc, hfg, hg, hgi⟩ := hf.exists_hasCompactSupport_integral_sub_le
    (ε := ε / 4) (by positivity)
  let S := cthickening 1 (tsupport g)
  have hS : IsCompact S := hgc.isCompact.cthickening
  let m : ℝ := μ.real S
  have hm : 0 ≤ m := measureReal_nonneg
  let e : ℝ := ε / (4 * (m + 1))
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.1
    (hgc.uniformContinuous_of_continuous hg) e he
  have hev : ∀ᶠ n in atTop, ρ n < min δ 1 :=
    hr.eventually (eventually_lt_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn => ?_⟩
  have hρ := hN n hn
  have hk := hK n
  have hgap : ∀ z, |slide μ g (K n) z - g z| ≤ S.indicator (fun _ => e) z := by
    intro z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      have hb : ∀ y ∈ closedBall z (ρ n), g y ∈ Icc (g z - e) (g z + e) := by
        intro y hy
        have h1 := hδg (lt_of_le_of_lt (mem_closedBall.1 hy) (hρ.trans_le (min_le_left _ _)))
        rw [Real.dist_eq, abs_sub_lt_iff] at h1
        constructor <;> linarith [h1.1, h1.2]
      have h2 := slide_range hgi.locallyIntegrable hk.2.1.continuous hk.2.2.1 hk.2.2.2.1
        hk.2.2.2.2.1 hk.2.2.2.2.2.1 hb
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2]
    · rw [indicator_of_notMem hz]
      have h0 : EqOn g (fun _ => 0) (closedBall z (ρ n)) := by
        intro y hy
        apply image_eq_zero_of_notMem_tsupport
        intro hh
        apply hz
        refine mem_cthickening_of_dist_le z y 1 _ hh ?_
        rw [dist_comm]
        exact (mem_closedBall.1 hy).trans (hρ.le.trans (min_le_right _ _))
      rw [slide_congr hk.2.2.2.1 h0, slide_const hk, h0 (mem_closedBall_self hk.1.le)]
      simp
  have hgs := (hk.mass hgi).1
  have hfs := (hk.mass hf).1
  have h1 : ∫ z, |slide μ g (K n) z - g z| ∂μ ≤ m * e := by
    refine (integral_mono (hgs.sub hgi).abs
      ((integrable_indicator_iff hS.measurableSet).2
        (integrableOn_const hS.measure_lt_top.ne)) hgap |>.trans ?_)
    · rw [integral_indicator hS.measurableSet, setIntegral_const, smul_eq_mul]
  have h2 : ∫ z, |slide μ (fun z => f z - g z) (K n) z| ∂μ ≤ ε / 4 :=
    (integral_abs_slide_le hk (hf.sub hgi)).trans hfg
  have h3 : ∫ z, |slide μ f (K n) z - f z| ∂μ ≤
      ∫ z, (|slide μ (fun z => f z - g z) (K n) z| + |slide μ g (K n) z - g z| +
        |f z - g z|) ∂μ := by
    apply integral_mono (hfs.sub hf).abs
    · exact (((hk.mass (hf.sub hgi)).1.abs.add (hgs.sub hgi).abs).add (hf.sub hgi).abs)
    intro z
    dsimp only
    rw [slide_sub hk hf.locallyIntegrable hgi.locallyIntegrable]
    have : slide μ f (K n) z - f z = (slide μ f (K n) z - slide μ g (K n) z) +
      (slide μ g (K n) z - g z) - (f z - g z) := by ring
    change |slide μ f (K n) z - f z| ≤ _
    rw [this]
    exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  rw [integral_add, integral_add] at h3
  · have h4 : ∫ z, |f z - g z| ∂μ ≤ ε / 4 := hfg
    have h5 : m * e < ε / 4 := by
      have : (m + 1) * e = ε / 4 := by dsimp [e]; field_simp
      nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun z => abs_nonneg _)]
    linarith
  · exact (hk.mass (hf.sub hgi)).1.abs
  · exact (hgs.sub hgi).abs
  · exact ((hk.mass (hf.sub hgi)).1.abs.add (hgs.sub hgi).abs)
  · exact (hf.sub hgi).abs

/-- Pairing with a bounded continuous function passes to integral limits. -/
theorem tendsto_integral_mul_of_abs {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {u : ℕ → X → ℝ} {v φ : X → ℝ} {C : ℝ}
    (hu : ∀ n, Integrable (u n) ν) (hv : Integrable v ν)
    (hφ : AEStronglyMeasurable φ ν) (hC : ∀ x, |φ x| ≤ C)
    (h : Tendsto (fun n => ∫ z, |u n z - v z| ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, u n z * φ z ∂ν) atTop (𝓝 (∫ z, v z * φ z ∂ν)) := by
  have hi {w : X → ℝ} (hw : Integrable w ν) : Integrable (fun z => w z * φ z) ν :=
    hw.mul_bdd hφ (Eventually.of_forall hC)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using h.const_mul C)
  rw [← integral_sub (hi (hu n)) (hi hv), ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono
  · exact ((hi (hu n)).sub (hi hv)).norm
  · exact ((hu n).sub hv).abs.const_mul C
  intro z
  dsimp only
  rw [← sub_mul, Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC z) (abs_nonneg _)

/-- Averages of a locally integrable function converge weakly. -/
theorem tendsto_integral_slide_mul {ρ : ℕ → ℝ} {K : ℕ → E → ℝ} {φ : E → ℝ}
    (hr : Tendsto ρ atTop (𝓝 0)) (hK : ∀ n, IsAverageKernel μ (ρ n) (K n))
    (hf : LocallyIntegrable f μ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => ∫ z, slide μ f (K n) z * φ z ∂μ) atTop (𝓝 (∫ z, f z * φ z ∂μ)) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let S := cthickening 1 (tsupport φ)
  have hS : IsCompact S := hc.isCompact.cthickening
  have hF : Integrable (S.indicator f) μ :=
    (hf.integrableOn_isCompact hS).integrable_indicator hS.measurableSet
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hc
  have h1 := tendsto_integral_mul_of_abs (fun n => ((hK n).mass hF).1) hF
    hφ.aestronglyMeasurable hC (tendsto_integral_abs_slide_sub hr hK hF)
  have h2 : (∫ z, S.indicator f z * φ z ∂μ) = ∫ z, f z * φ z ∂μ := by
    congr 1
    funext z
    by_cases hz : z ∈ tsupport φ
    · rw [indicator_of_mem (self_subset_cthickening _ hz)]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [hr.eventually (eventually_lt_nhds zero_lt_one)] with n hn
  congr 1
  funext z
  by_cases hz : z ∈ tsupport φ
  · congr 1
    apply slide_congr (hK n).2.2.2.1
    intro y hy
    rw [indicator_of_mem]
    exact mem_cthickening_of_dist_le y z 1 _ hz ((mem_closedBall.1 hy).trans hn.le)
  · simp [image_eq_zero_of_notMem_tsupport hz]

end Approx

end KahlerExtension
