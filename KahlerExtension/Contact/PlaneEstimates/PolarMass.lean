module

public import KahlerExtension.Contact.PlaneEstimates.PolarCutoffs

/-!
# The mass tests from normalized poles

In Lemma 6.1(a), subtract the positive level and add a fixed
multiple of the normalized poles. The derivative of the cubic
profile eventually has the lower bound obtained at half the level.
-/

public section

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D N F : Set E} {θ q : E → ℝ} {c t s B : ℝ}

/-- Let θ ≥ 0 be a C² cutoff with compact support, equal to 1 on `N`, with Levi form at most B
|·|². Let q be C² with q ≤ s and Levi form at least c |·|² on the support of θ, and with q ≥ 2 t
on `N`, where t > 0. If normalized poles exist on the support of θ, for the part where q ≥ t, and
`F` contains the points of the support of dθ with q ≥ t, then the mass tests hold with the
constants 3 (t / 2)² c, s³ and B. -/
theorem HasPlanePoles.massTests (h : HasPlanePoles D (tsupport θ) (tsupport θ ∩ {z | t ≤ q z}))
    (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) (hθ₀ : ∀ z, 0 ≤ θ z)
    (hθn : ∀ z ∈ N, θ z = 1) (hB : ∀ z v, leviValue θ z v ≤ B * ‖v‖ ^ 2)
    (hF : tsupport (fderiv ℝ θ) ∩ {z | t ≤ q z} ⊆ F)
    (ht : 0 < t) (hc : 0 < c) (hs : 0 ≤ s) (hq : ContDiff ℝ 2 q)
    (hup : ∀ z ∈ tsupport θ, q z ≤ s)
    (hlev : ∀ z ∈ tsupport θ, ∀ v, c * ‖v‖ ^ 2 ≤ leviValue q z v)
    (hN : ∀ z ∈ N, 2 * t ≤ q z) :
    HasPlaneMassTests D N F (3 * (t / 2) ^ 2 * c) (s ^ 3) B := by
  obtain ⟨v, hv, hlim⟩ := h
  let r : ℕ → E → ℝ := fun j z => q z + (-t) + (s + 1) * v j z
  have hrc (j : ℕ) : ContDiff ℝ 2 (r j) := by
    dsimp [r]
    exact (hq.add contDiff_const).add (contDiff_const.mul (hv j).1)
  have hneg (j : ℕ) (z : E) (hz : z ∈ tsupport θ) : v j z ≤ 0 := (hv j).2.1 z hz |>.1
  have hr_upper (j : ℕ) (z : E) (hz : z ∈ tsupport θ) : r j z ≤ s := by
    have hvz := hneg j z hz
    have hmul : (s + 1) * v j z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hvz
    dsimp [r]
    linarith [hup z hz]
  have hr_levi (j : ℕ) (z : E) (hz : z ∈ tsupport θ) (w : E) :
      c * ‖w‖ ^ 2 ≤ leviValue (r j) z w := by
    have hvL := (hv j).2.1 z hz |>.2 w
    have hh := hlev z hz w
    have hmul : 0 ≤ (s + 1) * leviValue (v j) z w := by positivity
    dsimp [r]
    rw [leviValue_add (hq.contDiffAt.add contDiffAt_const)
      ((contDiffAt_const.mul (hv j).1.contDiffAt)) w,
      leviValue_add hq.contDiffAt contDiffAt_const w, leviValue_const,
      leviValue_const_mul (s + 1) (hv j).1.contDiffAt w]
    linarith
  have hNs : N ⊆ tsupport θ := by
    intro z hz
    apply subset_tsupport θ
    simp [Function.mem_support, hθn z hz]
  refine ⟨θ, fun j => positiveCube ∘ r j, hθ, hθc, hθ₀, hθn, hB, ?_, ?_⟩
  · intro j
    refine ⟨positiveCube_contDiff.comp (hrc j), ?_, ?_, ?_⟩
    · intro z hz
      by_contra hzd
      have hrz : r j z < 0 := by
        by_cases hqz : t ≤ q z
        · have hvz := (hv j).2.2 z ⟨hz.1, hqz⟩ hzd
          have hspos : 0 < s + 1 := by linarith
          have hm : (s + 1) * v j z < -(s + 1) := by nlinarith
          dsimp [r]
          linarith [hup z hz.1]
        · have hm : (s + 1) * v j z ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) (hneg j z hz.1)
          dsimp [r]
          linarith
      have hev : ∀ᶠ x in 𝓝 z, r j x < 0 :=
        (hrc j).continuous.continuousAt.eventually (eventually_lt_nhds hrz)
      have hzero : (positiveCube ∘ r j) =ᶠ[𝓝 z] 0 := by
        filter_upwards [hev] with x hx
        change positiveCube (r j x) = 0
        simp [positiveCube, max_eq_right hx.le]
      exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) hz.2
    · intro z hz
      have hnon : 0 ≤ max (r j z) 0 := le_max_right _ _
      have hupper : max (r j z) 0 ≤ s := max_le (hr_upper j z hz) hs
      refine ⟨?_, ?_⟩
      · change max (r j z) 0 ^ 3 ∈ Icc (0 : ℝ) (s ^ 3)
        exact ⟨by positivity, pow_le_pow_left₀ hnon hupper 3⟩
      · intro w
        have hb := hr_levi j z hz w
        have hc0 : 0 ≤ c * ‖w‖ ^ 2 := by positivity
        have hr0 : 0 ≤ leviValue (r j) z w := le_trans hc0 hb
        have hm : 0 ≤ 3 * max (r j z) 0 ^ 2 * leviValue (r j) z w := by positivity
        have hh := leviValue_positiveCube (z := z) (hrc j).contDiffAt w
        linarith
    · intro z hz hnon
      apply hF
      refine ⟨hz, ?_⟩
      by_contra hqz
      change ¬ t ≤ q z at hqz
      have hzs : z ∈ tsupport θ := tsupport_fderiv_subset ℝ hz
      have hm : (s + 1) * v j z ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (hneg j z hzs)
      have hrz : r j z ≤ 0 := by dsimp [r]; linarith
      have : (positiveCube ∘ r j) z = 0 := by simp [positiveCube, max_eq_right hrz]
      exact hnon this
  · have hlim' : ∀ᵐ z ∂(complexVolume E).restrict (N ∩ D),
        Tendsto (fun j => v j z) atTop (𝓝 0) :=
      ae_mono (Measure.restrict_mono (inter_subset_inter_left D hNs) le_rfl) hlim
    have hset : MeasurableSet {z : E | 2 * t ≤ q z} :=
      (isClosed_le continuous_const hq.continuous).measurableSet
    have haeq : ∀ᵐ z ∂(complexVolume E).restrict (N ∩ D), 2 * t ≤ q z := by
      have hsub : N ∩ D ⊆ {z : E | 2 * t ≤ q z} := fun z hz => hN z hz.1
      exact ae_mono (Measure.restrict_mono hsub le_rfl) (ae_restrict_mem hset)
    have haes : ∀ᵐ z ∂(complexVolume E).restrict (N ∩ D), z ∈ tsupport θ := by
      exact ae_mono (Measure.restrict_mono (inter_subset_left.trans hNs) le_rfl)
        (ae_restrict_mem hθc.measurableSet)
    filter_upwards [hlim', haeq, haes] with z hz hqz hzs
    have hzr : Tendsto (fun j => r j z) atTop (𝓝 (q z - t)) := by
      dsimp [r]
      simpa [sub_eq_add_neg] using tendsto_const_nhds.add (hz.const_mul (s + 1))
    have hevent : ∀ᶠ j in atTop, t / 2 < r j z :=
      hzr.eventually (eventually_gt_nhds (by linarith))
    filter_upwards [hevent] with j hj w
    have hb := hr_levi j z hzs w
    have hcomp := leviValue_positiveCube (z := z) (hrc j).contDiffAt w
    have hmax : t / 2 ≤ max (r j z) 0 := le_trans hj.le (le_max_left _ _)
    have hsq : (t / 2) ^ 2 ≤ max (r j z) 0 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmax 2
    have hpos : 0 ≤ c * ‖w‖ ^ 2 := by positivity
    have hm1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 3 * max (r j z) 0 ^ 2 by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hsq hpos
    nlinarith

end KahlerExtension
