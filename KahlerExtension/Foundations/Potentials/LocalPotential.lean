module

public import KahlerExtension.Foundations.Current.SlideClosed
public import KahlerExtension.Foundations.Current.SlideDiagonal
public import KahlerExtension.Foundations.Levi.LeviClosed
public import KahlerExtension.Foundations.Levi.LeviOperator
public import KahlerExtension.Foundations.Potentials.Pluriharmonic
public import KahlerExtension.Foundations.Potentials.SmoothPotential
public import KahlerExtension.Foundations.Averages.SlideSwap

/-!
# Local potentials of the zero extension

For Theorem 1.2(b). Near each point, the Newtonian potential $u_0$ of the trace has the
correct trace. The smoothed remainders $A_\varepsilon-dd^cu_{0,\varepsilon}$ are closed with
zero trace, so their coefficients are harmonic. By the mean value property for radial
kernels they do not depend on $\varepsilon$, and `exists_smooth_levi_potential` gives a
smooth correction.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

section Local

variable {D V : Set E} {A : E → E →L[ℂ] E} {f k : E → ℝ} {r : ℝ}

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Levi form at `y` of the reflected and translated function `z ↦ k (x - z)` is the Levi form
of `k` at `x - y`. -/
theorem leviValue_reflect (hk : ContDiff ℝ ∞ k) (x y v : E) :
    leviValue (fun z => k (x - z)) y v = leviValue k (x - y) v := by
  have ha := leviValue_affine x (-ContinuousLinearMap.id ℂ E) y v
    (show ContDiffAt ℝ 2 k (x + (-ContinuousLinearMap.id ℂ E) y) by
      exact (hk.of_le (by simp)).contDiffAt)
  have hn : leviValue k (x - y) (-v) = leviValue k (x - y) v := by
    simpa using leviValue_smul k (x - y) v (-1 : ℂ)
  rw [← hn]
  simpa [sub_eq_add_neg] using ha

/-- Averaging a smooth function commutes with its Levi form. -/
theorem slide_leviValue {μ : Measure E} [μ.IsAddHaarMeasure] (hf : ContDiff ℝ ∞ f)
    (hk : IsAverageKernel μ r k) (x v : E) :
    slide μ (fun y => leviValue f y v) k x = leviValue (slide μ f k) x v := by
  rw [slide_levi hf.continuous.locallyIntegrable hk.2.1 hk.2.2.1]
  have h := integral_levi_parts (μ := μ) (hf.of_le (by simp))
    (g := fun z => k (x - z)) ((hk.2.1.of_le (by simp)).comp (contDiff_const.sub contDiff_id))
    (hk.2.2.1.comp_homeomorph (Homeomorph.subLeft x)) v
  simp only [leviValue_reflect hk.2.1] at h
  unfold slide
  rw [← h]
  simp only [mul_comm]

attribute [local instance] InnerProductSpace.complexToReal in
/-- The mean value property for the Levi form of a harmonic function. -/
theorem IsRadialKernel.slide_levi_eq {μ : Measure E} [μ.IsAddHaarMeasure]
    (hk : IsRadialKernel μ r k) (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V)
    (hh : InnerProductSpace.HarmonicOnNhd f V) {z : E} (hz : closedBall z r ⊆ V) (v : E) :
    slide μ (fun y => leviValue f y v) k z = leviValue f z v := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨F, hF, hFf⟩ := exists_smooth_global hV hf (isCompact_closedBall z r) hz
  let W : Set E := {x | F =ᶠ[𝓝 x] f} ∩ V
  have hW : IsOpen W := isOpen_setOfPred_eventually_nhds.inter hV
  have hzW : closedBall z r ⊆ W := fun x hx => ⟨hFf x hx, hz hx⟩
  obtain ⟨δ, hδ, hδW⟩ := (isCompact_closedBall z r).exists_cthickening_subset_open hW hzW
  have h1 : slide μ F k =ᶠ[𝓝 z] F := by
    filter_upwards [ball_mem_nhds z hδ] with y hy
    apply hk.slide_eq
    intro w hw
    have hwW : w ∈ W := by
      apply hδW
      refine mem_cthickening_of_dist_le w (w + (z - y)) δ _ ?_ ?_
      · rw [mem_closedBall, dist_eq_norm] at hw ⊢
        rwa [show w + (z - y) - z = w - y by abel]
      · rw [dist_eq_norm, show w - (w + (z - y)) = y - z by abel, ← dist_eq_norm]
        exact (mem_ball.1 hy).le
    exact (InnerProductSpace.harmonicAt_congr_nhds hwW.1).2 (hh w hwW.2)
  have h2 : slide μ (fun y => leviValue f y v) k z = slide μ (fun y => leviValue F y v) k z :=
    slide_congr hk.1.2.2.2.1 (fun y hy => (leviValue_congr_nhds (hFf y hy) v).symm)
  rw [h2, slide_leviValue hF hk.1, leviValue_congr_nhds h1,
    leviValue_congr_nhds (hFf z (mem_closedBall_self hk.1.1.le))]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- The real alternating form `realTwoForm` of a difference of operators is the difference of the
alternating forms. -/
theorem realTwoForm_sub (S T : E →L[ℂ] E) (v w : E) :
    realTwoForm (S - T) v w = realTwoForm S v w - realTwoForm T v w := by
  simp [realTwoForm, inner_sub_right]
  ring

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- The quadratic form `formValue` of a difference of operators is the difference of the quadratic
forms. -/
theorem formValue_sub (S T : E →L[ℂ] E) (v : E) :
    formValue (S - T) v = formValue S v - formValue T v := by
  simp [formValue, inner_sub_right]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- The difference of two operator fields that are smooth on the whole space and closed on `N` is
closed on `N`. -/
theorem IsClassicallyClosed.sub {N : Set E} {S T : E → E →L[ℂ] E} (hS : IsClassicallyClosed N S)
    (hT : IsClassicallyClosed N T) (hS' : ContDiff ℝ ∞ S) (hT' : ContDiff ℝ ∞ T) :
    IsClassicallyClosed N (fun z => S z - T z) := by
  have hd {S : E → E →L[ℂ] E} (h : ContDiff ℝ ∞ S) (x v w : E) :
      DifferentiableAt ℝ (fun z => realTwoForm (S z) v w) x :=
    (((realTwoForm_contDiffOn (D := univ) (h.of_le (by simp)).contDiffOn v w).contDiffAt
      univ_mem).differentiableAt (by norm_num))
  intro x hx v w t
  simp only [realTwoForm_sub]
  rw [fderiv_fun_sub (hd hS' _ _ _) (hd hT' _ _ _), fderiv_fun_sub (hd hS' _ _ _) (hd hT' _ _ _),
    fderiv_fun_sub (hd hS' _ _ _) (hd hT' _ _ _)]
  have h1 := hS x hx v w t
  have h2 := hT x hx v w t
  simp only [sub_apply]
  linarith

/-- A locally integrable function whose distributional Levi form on `V` is the extension
by zero of the form given on `D`. The integrability of the right-hand side is not part of the
definition. Where the predicate is used, the coefficients are locally integrable on `V`. -/
def IsWeakPotential (D V : Set E) (A : E → E →L[ℂ] E) (w : E → ℝ) : Prop :=
  LocallyIntegrableOn w V (complexVolume E) ∧
  ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ V → ∀ v : E,
    ∫ z, w z * leviValue g z v ∂complexVolume E =
      ∫ z in D, g z * formValue (A z) v ∂complexVolume E

attribute [local instance] InnerProductSpace.complexToReal in
/-- Local potentials of a closed zero extension, by the Newtonian potential of the trace. -/
theorem exists_local_potential (hdim : 2 ≤ Module.finrank ℂ E) (hD : IsOpen D) {p : E} {R : ℝ}
    (hR : 0 < R)
    (hi : ∀ a b : E, IntegrableOn (fun z => realTwoForm (A z) a b) (ball p (4 * R) ∩ D)
      (complexVolume E))
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ ball p (4 * R) →
      ∀ a b c, exteriorTest (complexVolume E) D A f a b c = 0) :
    ∃ u : E → ℝ, IsWeakPotential D (ball p R) A u := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let μ : Measure E := complexVolume E
  let U := ball p (4 * R)
  let b := stdOrthonormalBasis ℂ E
  let a : E → E → ℝ := fun v => localDiagonal U D A v
  have ha (v : E) : Integrable (a v) μ := diagonal_integrable hi isOpen_ball hD v
  let τ : E → ℝ := fun z => ∑ j, a (b j) z
  have hτ : Integrable τ μ := integrable_finsetSum _ (fun j _ => ha (b j))
  have hτc : HasCompactSupport τ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p (4 * R))
    intro z hz
    by_contra hn
    apply hz
    apply Finset.sum_eq_zero
    intro j _
    exact indicator_of_notMem (fun hh : z ∈ U ∩ D => hn (ball_subset_closedBall hh.1)) _
  obtain ⟨u₀, hu₀, hu₀τ⟩ := exists_trace_potential hdim b hτ hτc
  obtain ⟨ρ, K, hρ, hK⟩ := radial_family μ hR
  have hKa (n : ℕ) : IsAverageKernel μ (ρ n) (K n) := (hK n).2.1
  let f : ℕ → E → ℝ := fun n => slide μ u₀ (K n)
  have hf (n : ℕ) : ContDiff ℝ ∞ (f n) := slide_contDiff hu₀ (hKa n).2.1 (hKa n).2.2.1
  have hfa (n : ℕ) (v : E) : ContDiff ℝ ∞ (slide μ (a v) (K n)) :=
    slide_contDiff (ha v).locallyIntegrable (hKa n).2.1 (hKa n).2.2.1
  choose B hB hBs using fun n => exists_field_slide hi isOpen_ball hD (hKa n)
  obtain ⟨L, hL⟩ := exists_levi_operator E
  let N : Set E := ball p (3 * R)
  have hsubN {ρ' : ℝ} (hρ' : ρ' ≤ R) {x : E} (hx : x ∈ N) : closedBall x ρ' ⊆ U := by
    intro y hy
    have := dist_triangle y x p
    have h1 := mem_closedBall.1 hy
    have h2 : dist x p < 3 * R := hx
    change dist y p < 4 * R
    linarith
  have hBcl (n : ℕ) : IsClassicallyClosed N (B n) :=
    isClassicallyClosed_of_slide hi h isOpen_ball hD (hKa n)
      (fun x hx => hsubN (hK n).1 hx) (hBs n)
  have hBd (n : ℕ) (z v : E) : formValue (B n z) v = slide μ (a v) (K n) z :=
    diagonal_of_slide (hBs n) z v
  let T : ℕ → E → E →L[ℂ] E := fun n z => L (fderiv ℝ (fderiv ℝ (f n)) z)
  have hT (n : ℕ) := levi_field L hL (hf n)
  let S : ℕ → E → E →L[ℂ] E := fun n z => B n z - T n z
  have hS (n : ℕ) : ContDiff ℝ ∞ (S n) := (hB n).sub (hT n).1
  have hScl (n : ℕ) : IsClassicallyClosed N (S n) :=
    (hBcl n).sub (isClassicallyClosed_of_levi (hf n) (hT n).2.2 N) (hB n) (hT n).1
  have hSd (n : ℕ) (z v : E) :
      formValue (S n z) v = slide μ (a v) (K n) z - leviValue (f n) z v := by
    rw [show S n z = B n z - T n z from rfl, formValue_sub, hBd, (hT n).2.1]
  choose q hq hqS using fun n => exists_smooth_levi_potential (isOpen_ball : IsOpen N)
    (convex_ball p (3 * R)) (hS n).contDiffOn (hScl n)
  have hqd (n : ℕ) {z : E} (hz : z ∈ N) (v : E) :
      leviValue (q n) z v = slide μ (a v) (K n) z - leviValue (f n) z v := by
    rw [hqS n z hz, hSd]
  -- the trace of the remainder vanishes
  have htrace (n : ℕ) (z : E) : ∑ j, leviValue (f n) z (b j) = ∑ j, slide μ (a (b j)) (K n) z := by
    have hk := hKa n
    have hgC : ContDiff ℝ ∞ (fun y => K n (z - y)) :=
      hk.2.1.comp (contDiff_const.sub contDiff_id)
    have hgc : HasCompactSupport (fun y => K n (z - y)) :=
      hk.2.2.1.comp_homeomorph (Homeomorph.subLeft z)
    have h1 := hu₀τ (fun y => K n (z - y)) (hgC.of_le (by simp)) hgc
    simp only [Finset.mul_sum, τ, Finset.sum_mul] at h1
    rw [integral_finsetSum _ (fun j _ => integrable_mul_levi (V := univ)
        (hu₀.locallyIntegrableOn _) (hgC.of_le (by simp)) hgc (subset_univ _) (b j)),
      integral_finsetSum _ (fun j _ => slide_integrable hk (ha (b j)).locallyIntegrable z)] at h1
    simp only [leviValue_reflect hk.2.1] at h1
    rw [← show (∑ j, ∫ y, a (b j) y * K n (z - y) ∂μ) = ∑ j, slide μ (a (b j)) (K n) z from rfl,
      ← h1]
    apply Finset.sum_congr rfl
    intro j _
    exact slide_levi hu₀ hk.2.1 hk.2.2.1 z (b j)
  have hharm (n : ℕ) : InnerProductSpace.HarmonicOnNhd (q n) N := by
    intro z hz
    refine ⟨((hq n).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by simp), ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    rw [laplacian_eq_sum_levi b]
    simp only [hqd n hy, Finset.sum_sub_distrib, htrace, sub_self, mul_zero, Pi.zero_apply]
  -- the remainder does not depend on the smoothing
  have hswap (n m : ℕ) (z v : E) :
      slide μ (fun y => slide μ (a v) (K n) y - leviValue (f n) y v) (K m) z =
        slide μ (fun y => slide μ (a v) (K m) y - leviValue (f m) y v) (K n) z := by
    rw [slide_sub (hKa m) (hfa n v).continuous.locallyIntegrable
        (continuous_leviValue ((hf n).of_le (by simp)) v).locallyIntegrable,
      slide_sub (hKa n) (hfa m v).continuous.locallyIntegrable
        (continuous_leviValue ((hf m).of_le (by simp)) v).locallyIntegrable,
      slide_leviValue (hf n) (hKa m), slide_leviValue (hf m) (hKa n)]
    have h1 := slide_swap (u := a v) (hKa n).2.1.continuous (hKa n).2.2.1
      (hKa m).2.1.continuous (hKa m).2.2.1 (ha v).locallyIntegrable
    have h2 := slide_swap (u := u₀) (hKa n).2.1.continuous (hKa n).2.2.1
      (hKa m).2.1.continuous (hKa m).2.2.1 hu₀
    rw [h1, show slide μ (f n) (K m) = slide μ (f m) (K n) from h2]
  have hball {n : ℕ} {z : E} (hz : z ∈ closedBall p R) : closedBall z (ρ n) ⊆ N := by
    intro y hy
    have := dist_triangle y z p
    have h1 := mem_closedBall.1 hy
    have h2 : dist z p ≤ R := hz
    have h3 := (hK n).1
    change dist y p < 3 * R
    linarith
  have hmean (n m : ℕ) {z : E} (hz : z ∈ closedBall p R) (v : E) :
      leviValue (q n) z v =
        slide μ (fun y => slide μ (a v) (K n) y - leviValue (f n) y v) (K m) z := by
    rw [← (hK m).2.slide_levi_eq isOpen_ball (hq n) (hharm n) (hball hz) v]
    exact slide_congr (hKa m).2.2.2.1 (fun y hy => hqd n (hball hz hy) v)
  have hindep (n : ℕ) {z : E} (hz : z ∈ closedBall p R) (v : E) :
      leviValue (q 0) z v = leviValue (q n) z v := by
    rw [hmean 0 n hz, hmean n 0 hz, hswap]
  obtain ⟨F, hF, hFq⟩ := exists_smooth_global isOpen_ball (hq 0) (isCompact_closedBall p R)
    (closedBall_subset_ball (by linarith : R < 3 * R))
  have huF : LocallyIntegrable (fun z => u₀ z + F z) μ := hu₀.add hF.continuous.locallyIntegrable
  refine ⟨fun z => u₀ z + F z, huF.locallyIntegrableOn _, ?_⟩
  intro g hg hgc hgs v
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by simp)
  have hstep (n : ℕ) : (∫ z, f n z * leviValue g z v ∂μ) + ∫ z, F z * leviValue g z v ∂μ =
      ∫ z, slide μ (a v) (K n) z * g z ∂μ := by
    have hint {w : E → ℝ} (hw : ContDiff ℝ ∞ w) :
        Integrable (fun z => g z * leviValue w z v) μ :=
      (hg.continuous.mul (continuous_leviValue (hw.of_le (by simp))
        v)).integrable_of_hasCompactSupport hgc.mul_right
    rw [← integral_levi_parts ((hf n).of_le (by simp)) hg2 hgc v,
      ← integral_levi_parts (hF.of_le (by simp)) hg2 hgc v,
      ← integral_add (hint (hf n)) (hint hF)]
    congr 1
    funext z
    by_cases hz : z ∈ tsupport g
    · have hzR := ball_subset_closedBall (hgs hz)
      rw [leviValue_congr_nhds (hFq z hzR), hindep n hzR,
        hqd n (ball_subset_ball (by linarith) (hgs hz))]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hl1 := (tendsto_integral_slide_mul hρ hKa hu₀ (continuous_leviValue hg2 v)
    (hasCompactSupport_leviValue hgc v)).add_const (∫ z, F z * leviValue g z v ∂μ)
  have hl2 := tendsto_integral_slide_mul hρ hKa (ha v).locallyIntegrable hg.continuous hgc
  have hlim := tendsto_nhds_unique (hl1.congr hstep) hl2
  have h1 : (∫ z, (u₀ z + F z) * leviValue g z v ∂μ) =
      (∫ z, u₀ z * leviValue g z v ∂μ) + ∫ z, F z * leviValue g z v ∂μ := by
    simp only [add_mul]
    exact integral_add
      (integrable_mul_levi (V := univ) (hu₀.locallyIntegrableOn _) hg2 hgc (subset_univ _) v)
      (integrable_mul_levi (V := univ) (hF.continuous.locallyIntegrable.locallyIntegrableOn _)
        hg2 hgc (subset_univ _) v)
  rw [h1, hlim, ← integral_indicator hD.measurableSet]
  congr 1
  funext z
  by_cases hzD : z ∈ D
  · by_cases hzU : z ∈ U
    · simp [a, localDiagonal, hzD, hzU, mul_comm]
    · have : g z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hh
        exact hzU (ball_subset_ball (by linarith) (hgs hh))
      simp [this, hzD]
  · simp [a, localDiagonal, hzD]

end Local

end KahlerExtension
