module

public import KahlerExtension.Foundations.MongeAmpere.Pointwise
public import KahlerExtension.Foundations.Plane.Uniform
public import KahlerExtension.Foundations.MongeAmpere.RadialCut

/-!
# Uniform mass bounds

The Chern-Levine-Nirenberg estimates used in Lemma 3.3, in the form needed
for tests which are smooth and plurisubharmonic with values in the unit
interval on a closed ball. All constants are independent of the test. The
induction removes one vector of the frame at each step. For a closed field
the bound is linear in its mass, so it passes to limits.
-/

@[expose] public section

noncomputable section

open Set Matrix Finset Filter Topology MeasureTheory Metric
open scoped ContDiff InnerProductSpace ComplexOrder ComplexConjugate

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {N : Set E} {m : ℕ} {e : Fin m → E} {C : E → Matrix (Fin m) (Fin m) ℂ}
  {u w θ γ : E → ℝ} {p : E} {r s K : ℝ}

/-- Nonnegative smooth functions supported in a closed ball. -/
def IsBallTest (p : E) (s : ℝ) (θ : E → ℝ) : Prop :=
  ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ closedBall p s ∧ ∀ z, 0 ≤ θ z

omit [MeasurableSpace E] [BorelSpace E] in
/-- For s < r with r > 0 there are a radius s₁ < r and a smooth cutoff with values in [0, 1],
supported in the closed ball of radius s₁ about `p`, that equals 1 on the closed ball of radius
`s`. -/
theorem exists_next_test (p : E) (hr : 0 < r) (hs : s < r) :
    ∃ s₁ < r, ∃ γ : E → ℝ, IsBallTest p s₁ γ ∧ (∀ z, γ z ≤ 1) ∧ ∀ z ∈ closedBall p s, γ z = 1 := by
  let a := max s (r / 2)
  have ha : 0 < a := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have har : a < r := max_lt hs (by linarith)
  obtain ⟨γ, h1, h2, h3, h4, h5, -⟩ := radial_cutoff p ha (show a < (a + r) / 2 by linarith)
  refine ⟨(a + r) / 2, by linarith, γ, ⟨h1, h2, h3.trans ball_subset_closedBall,
    fun z => (h4 z).1⟩, fun z => (h4 z).2, fun z hz => h5 ?_⟩
  exact closedBall_subset_closedBall (le_max_left _ _) hz

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- A divergence free matrix field in the sense of `IsCofactorField` is continuous on its set
`N`. -/
theorem IsCofactorField.continuousOn (hC : IsCofactorField N e C) : ContinuousOn C N := by
  apply continuousOn_pi.mpr
  intro k
  apply continuousOn_pi.mpr
  intro j
  exact (hC.smooth k j).continuousOn

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- The real part of the trace of the product of two continuous matrix fields is continuous. -/
theorem tracePair_continuousOn {A B : E → Matrix (Fin m) (Fin m) ℂ} (hA : ContinuousOn A N)
    (hB : ContinuousOn B N) : ContinuousOn (fun z => tracePair (A z) (B z)) N := by
  rw [continuousOn_iff_continuous_domRestrict] at hA hB ⊢
  exact Complex.continuous_re.comp (hA.matrix_mul hB).matrix_trace

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- The real part of the trace of a continuous matrix field is continuous. -/
theorem trace_continuousOn {A : E → Matrix (Fin m) (Fin m) ℂ} (hA : ContinuousOn A N) :
    ContinuousOn (fun z => (A z).trace.re) N := by
  rw [continuousOn_iff_continuous_domRestrict] at hA ⊢
  exact Complex.continuous_re.comp hA.matrix_trace

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- The function `gradPair` of a continuous matrix field and two continuous vector fields is
continuous. -/
theorem gradPair_continuousOn {A : E → Matrix (Fin m) (Fin m) ℂ} {a b : E → Fin m → ℂ}
    (hA : ContinuousOn A N) (ha : ContinuousOn a N) (hb : ContinuousOn b N) :
    ContinuousOn (fun z => gradPair (A z) (a z) (b z)) N := by
  rw [continuousOn_iff_continuous_domRestrict] at hA ha hb ⊢
  exact Complex.continuous_re.comp (hb.star.dotProduct (hA.matrix_mulVec ha))

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
/-- A weight supported in a compact set makes a continuous density integrable. -/
theorem weight_integrable (hθ : Continuous θ) (hθc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ N) {h : E → ℝ} (hh : ContinuousOn h N) :
    Integrable (fun z => θ z * h z) μ :=
  integrable_of_compact_support hθc hs (hθ.continuousOn.mul hh)
    (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])

/-- Testing a positive divergence free field against a Levi matrix. -/
theorem levi_trace_bound (hC : ContinuousOn C N) (hN : closedBall p r ⊆ N)
    (hp : ∀ z ∈ closedBall p r, (C z).PosSemidef) (he : Orthonormal ℂ e) (hsr : s < r)
    (hθ : IsBallTest p s θ) (hK0 : 0 ≤ K) (hK : ∀ z v, leviValue θ z v ≤ K * ‖v‖ ^ 2)
    (hγ : IsBallTest p r γ) (hγ1 : ∀ z ∈ closedBall p s, γ z = 1)
    (hw : Continuous w) (hw1 : ∀ z ∈ closedBall p r, w z ∈ Icc (0 : ℝ) 1) :
    Integrable (fun z => w z * tracePair (C z) (leviMatrix e θ z)) μ ∧
    Integrable (fun z => γ z * (C z).trace.re) μ ∧
    ∫ z, w z * tracePair (C z) (leviMatrix e θ z) ∂μ ≤ K * ∫ z, γ z * (C z).trace.re ∂μ := by
  have hsub : closedBall p s ⊆ closedBall p r := closedBall_subset_closedBall hsr.le
  have h1 : Integrable (fun z => w z * tracePair (C z) (leviMatrix e θ z)) μ := by
    apply integrable_of_compact_support hθ.2.1 ((hθ.2.2.1.trans hsub).trans hN)
    · exact hw.continuousOn.mul (tracePair_continuousOn hC
        (frameMatrix_levi_continuous hθ.1 e).continuousOn)
    · intro z hz
      simp [leviMatrix, frameMatrix_levi_zero hθ.1 e hz, tracePair]
  have h2 : Integrable (fun z => γ z * (C z).trace.re) μ :=
    weight_integrable hγ.1.continuous hγ.2.1 (hγ.2.2.1.trans hN) (trace_continuousOn hC)
  refine ⟨h1, h2, ?_⟩
  rw [← integral_const_mul]
  apply integral_mono h1 (h2.const_mul K)
  intro z
  dsimp only
  by_cases hz : z ∈ closedBall p r
  · have ht := trace_re_nonneg (hp z hz)
    by_cases hzθ : z ∈ tsupport θ
    · have hz' := hθ.2.2.1 hzθ
      rw [hγ1 z hz', one_mul]
      have h3 := tracePair_mono (hp z hz) (leviMatrix_le hθ.1 he (hK z))
      rw [tracePair_smul_one] at h3
      have h4 := hw1 z hz
      have h5 : 0 ≤ K * (C z).trace.re := mul_nonneg hK0 ht
      nlinarith [mul_nonneg h4.1 (sub_nonneg.mpr h3), mul_nonneg (sub_nonneg.mpr h4.2) h5]
    · simp only [leviMatrix, frameMatrix_levi_zero hθ.1 e hzθ, tracePair, mul_zero, trace_zero,
        Complex.zero_re]
      exact mul_nonneg hK0 (mul_nonneg (hγ.2.2.2 z) ht)
  · have h3 : z ∉ tsupport θ := fun h => hz (hsub (hθ.2.2.1 h))
    have h4 : z ∉ tsupport γ := fun h => hz (hγ.2.2.1 h)
    simp [leviMatrix, frameMatrix_levi_zero hθ.1 e h3, tracePair,
      image_eq_zero_of_notMem_tsupport h4]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- A nonnegative smooth function supported in a closed ball is a test for every larger concentric
closed ball. -/
theorem IsBallTest.mono {t : ℝ} (hθ : IsBallTest p s θ) (h : s ≤ t) : IsBallTest p t θ :=
  ⟨hθ.1, hθ.2.1, hθ.2.2.1.trans (closedBall_subset_closedBall h), hθ.2.2.2⟩

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- Removing one vector from an orthonormal frame leaves an orthonormal frame. -/
theorem orthonormal_remove {e : Fin (m + 1) → E} (he : Orthonormal ℂ e) (i : Fin (m + 1)) :
    Orthonormal ℂ (e ∘ i.succAbove) := he.comp _ Fin.succAbove_right_injective

/-- The product of a smooth test supported in a closed ball with the Monge-Ampere density of a
smooth function is integrable. -/
theorem frameMA_integrable (hθ : IsBallTest p s θ) (hu : ContDiff ℝ ∞ u) (e : Fin m → E) :
    Integrable (fun z => θ z * frameMA e u z) μ :=
  weight_integrable hθ.1.continuous hθ.2.1 (subset_univ _) (frameMA_continuous hu e).continuousOn

/-- The integral of the cofactor trace is a sum over smaller frames. -/
theorem integral_cofactor_trace (hθ : IsBallTest p s θ) (hu : ContDiff ℝ ∞ u)
    (e : Fin (m + 1) → E) :
    ∫ z, θ z * (leviMatrix e u z).adjugate.trace.re ∂μ =
      ∑ i : Fin (m + 1), ∫ z, θ z * frameMA (e ∘ i.succAbove) u z ∂μ := by
  simp only [cofactor_trace, Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => frameMA_integrable hθ hu _

/-- Uniform bound of the Monge-Ampere mass on every orthonormal frame. -/
theorem frameMA_mass_bound (μ : Measure E) [μ.IsAddHaarMeasure] (p : E) (hr : 0 < r) (m : ℕ) :
    ∀ e : Fin m → E, Orthonormal ℂ e → ∀ s < r, ∀ θ, IsBallTest p s θ →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ u, IsUnitLeviTest (closedBall p r) u →
        ∫ z, θ z * frameMA e u z ∂μ ≤ M := by
  induction m with
  | zero =>
    intro e _ s _ θ hθ
    refine ⟨∫ z, θ z ∂μ, integral_nonneg hθ.2.2.2, fun u _ => ?_⟩
    simp [frameMA]
  | succ m ih =>
    intro e he s hs θ hθ
    obtain ⟨s₁, hs₁, γ, hγ, -, hγ1⟩ := exists_next_test p hr hs
    obtain ⟨K, hK0, hK⟩ := compact_levi_bound (hθ.1.of_le (by simp)) hθ.2.1
    choose M hM0 hM using fun i : Fin (m + 1) => ih _ (orthonormal_remove he i) s₁ hs₁ γ hγ
    refine ⟨K * ∑ i, M i, mul_nonneg hK0 (Finset.sum_nonneg fun i _ => hM0 i), fun u hu => ?_⟩
    have hf := cofactor_field hu.1 e
    have h1 := levi_trace_bound (μ := μ) hf.continuousOn (subset_univ _)
      (fun z hz => hu.cof_psd e hz) he hs hθ hK0 hK (hγ.mono hs₁.le) hγ1 hu.1.continuous
      (fun z hz => (hu.2 z hz).1)
    have h2 := hf.stokes (μ := μ) isOpen_univ
      (fun z _ => (frameMatrix_isHermitian e _).adjugate) hθ.1 hu.1
      (hθ.2.1.inter_right (isClosed_tsupport u)) (subset_univ _)
    simp only [tracePair_cofactor] at h2
    have h3 : ∫ z, θ z * (((m + 1 : ℕ) : ℝ) * frameMA e u z) ∂μ =
        ((m + 1 : ℕ) : ℝ) * ∫ z, θ z * frameMA e u z ∂μ := by
      rw [← integral_const_mul]
      congr 1
      ext z
      ring
    have h4 := h1.2.2
    rw [integral_cofactor_trace hγ hu.1] at h4
    have h5 : 0 ≤ ∫ z, θ z * frameMA e u z ∂μ := by
      apply integral_nonneg
      intro z
      by_cases hz : z ∈ closedBall p r
      · exact mul_nonneg (hθ.2.2.2 z) (hu.frameMA_nonneg e hz)
      · have : z ∉ tsupport θ := fun h =>
          hz (closedBall_subset_closedBall hs.le (hθ.2.2.1 h))
        simp [image_eq_zero_of_notMem_tsupport this]
    have h6 : ∑ i : Fin (m + 1), ∫ z, γ z * frameMA (e ∘ i.succAbove) u z ∂μ ≤ ∑ i, M i :=
      Finset.sum_le_sum fun i _ => hM i u hu
    have h7 := mul_le_mul_of_nonneg_left h6 hK0
    have h8 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    have h9 := h2.trans_le (h4.trans h7)
    rw [h3] at h9
    nlinarith

/-- Uniform bound of the energy of a test against its own cofactor matrix. -/
theorem frame_energy_bound (μ : Measure E) [μ.IsAddHaarMeasure] (p : E) (hr : 0 < r)
    (e : Fin (m + 1) → E) (he : Orthonormal ℂ e) (hs : s < r) (hθ : IsBallTest p s θ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u, IsUnitLeviTest (closedBall p r) u →
      Integrable (fun z => θ z * gradPair (leviMatrix e u z).adjugate
        (frameGrad e u z) (frameGrad e u z)) μ ∧
      ∫ z, θ z * gradPair (leviMatrix e u z).adjugate
        (frameGrad e u z) (frameGrad e u z) ∂μ ≤ M := by
  obtain ⟨s₁, hs₁, γ, hγ, -, hγ1⟩ := exists_next_test p hr hs
  obtain ⟨K, hK0, hK⟩ := compact_levi_bound (hθ.1.of_le (by simp)) hθ.2.1
  choose M hM0 hM using fun i : Fin (m + 1) =>
    frameMA_mass_bound μ p hr m _ (orthonormal_remove he i) s₁ hs₁ γ hγ
  refine ⟨K * ∑ i, M i, mul_nonneg hK0 (Finset.sum_nonneg fun i _ => hM0 i), fun u hu => ?_⟩
  let A : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun z => (leviMatrix e u z).adjugate
  have hf : IsCofactorField univ e A := cofactor_field hu.1 e
  have hgu : Continuous (frameGrad e u) := frameGrad_continuous (hu.1.of_le (by simp)) e
  have hi : Integrable (fun z => θ z * gradPair (A z) (frameGrad e u z) (frameGrad e u z)) μ :=
    weight_integrable hθ.1.continuous hθ.2.1 (subset_univ _)
      (gradPair_continuousOn hf.continuousOn hgu.continuousOn hgu.continuousOn)
  refine ⟨hi, ?_⟩
  -- the square of the test
  have h1 := levi_trace_bound (μ := μ) (w := fun z => u z ^ 2) hf.continuousOn
    (subset_univ _) (fun z hz => hu.cof_psd e hz) he hs hθ hK0 hK (hγ.mono hs₁.le) hγ1
    (hu.1.continuous.pow 2) (fun z hz => by
      have := (hu.2 z hz).1
      exact ⟨sq_nonneg _, pow_le_one₀ this.1 this.2⟩)
  have h2 := hf.integration_by_parts (μ := μ) (f := fun z => u z ^ 2) isOpen_univ
    ((hu.1.pow 2).of_le (by simp)) hθ.1 (hθ.2.1.inter_left (isClosed_tsupport _)) (subset_univ _)
  have h3 := hf.integration_by_parts (μ := μ) (f := fun z => θ z * u z) isOpen_univ
    ((hθ.1.mul hu.1).of_le (by simp)) hu.1
    ((HasCompactSupport.mul_right (f := θ) (f' := u) hθ.2.1).inter_right (isClosed_tsupport u))
    (subset_univ _)
  have hdu (z : E) : HasFDerivAt u (fderiv ℝ u z) z :=
    (hu.1.differentiable (by simp) z).hasFDerivAt
  have hdθ (z : E) : HasFDerivAt θ (fderiv ℝ θ z) z :=
    (hθ.1.differentiable (by simp) z).hasFDerivAt
  have g1 (z : E) : frameGrad e (fun z => u z ^ 2) z =
      ((2 * u z : ℝ) : ℂ) • frameGrad e u z := by
    ext j
    have : fderiv ℝ (fun z => u z ^ 2) z = (2 * u z) • fderiv ℝ u z := by
      have h := ((hdu z).pow 2).fderiv
      simpa using h
    simp only [frameGrad, dzPart, this, Pi.smul_apply, smul_eq_mul]
    simp
    ring
  have g2 (z : E) : frameGrad e (fun z => θ z * u z) z =
      ((θ z : ℝ) : ℂ) • frameGrad e u z + ((u z : ℝ) : ℂ) • frameGrad e θ z := by
    ext j
    have : fderiv ℝ (fun z => θ z * u z) z = θ z • fderiv ℝ u z + u z • fderiv ℝ θ z :=
      ((hdθ z).mul (hdu z)).fderiv
    simp only [frameGrad, dzPart, this, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    simp
    ring
  have hsym (z : E) := gradPair_symm (frameMatrix_isHermitian e (smoothLeviField u z)).adjugate
  -- the product with the test itself has a sign
  have hpos : 0 ≤ ∫ z, θ z * u z * tracePair (A z) (leviMatrix e u z) ∂μ := by
    apply integral_nonneg
    intro z
    by_cases hz : z ∈ closedBall p r
    · exact mul_nonneg (mul_nonneg (hθ.2.2.2 z) (hu.2 z hz).1.1)
        (tracePair_nonneg (hu.cof_psd e hz) (hu.leviMatrix_psd e hz))
    · have : z ∉ tsupport θ := fun h => hz (closedBall_subset_closedBall hs.le (hθ.2.2.1 h))
      simp [image_eq_zero_of_notMem_tsupport this]
  have h2i := h2.2.1
  have h2e := h2.2.2
  have h3e := h3.2.2
  simp only [g1, gradPair_smul_left] at h2i h2e
  simp only [g2, gradPair_add_left, gradPair_smul_left] at h3e
  have hi2 : Integrable (fun z => u z * gradPair (A z) (frameGrad e θ z) (frameGrad e u z)) μ := by
    have h := h2i.const_mul (1 / 2)
    refine h.congr (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hsym z (frameGrad e θ z)]
    ring
  rw [integral_add hi hi2] at h3e
  have h2e' : ∫ z, 2 * u z * gradPair (A z) (frameGrad e u z) (frameGrad e θ z) ∂μ =
      2 * ∫ z, u z * gradPair (A z) (frameGrad e θ z) (frameGrad e u z) ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [hsym z (frameGrad e θ z)]
    ring
  rw [h2e'] at h2e
  have h4 := h1.2.2
  rw [integral_cofactor_trace hγ hu.1] at h4
  have h6 : ∑ i : Fin (m + 1), ∫ z, γ z * frameMA (e ∘ i.succAbove) u z ∂μ ≤ ∑ i, M i :=
    Finset.sum_le_sum fun i _ => hM i u hu
  have h7 := mul_le_mul_of_nonneg_left h6 hK0
  have h8 : 0 ≤ K * ∑ i, M i := mul_nonneg hK0 (Finset.sum_nonneg fun i _ => hM0 i)
  have hpos' : 0 ≤ ∫ z, θ z * u z * tracePair (A z) (frameMatrix e (smoothLeviField u z)) ∂μ := hpos
  have h4' : ∫ z, u z ^ 2 * tracePair (A z) (frameMatrix e (smoothLeviField θ z)) ∂μ ≤
    K * ∑ i : Fin (m + 1), ∫ z, γ z * frameMA (e ∘ i.succAbove) u z ∂μ := h4
  change ∫ z, θ z * gradPair (A z) (frameGrad e u z) (frameGrad e u z) ∂μ ≤ _
  linarith

/-- The mass of a closed positive field against the cofactor matrix of a test.
The bound is linear in the field. -/
theorem closed_mass_bound (μ : Measure E) [μ.IsAddHaarMeasure] (p : E) (hr : 0 < r) (m : ℕ) :
    ∀ e : Fin m → E, Orthonormal ℂ e → ∀ s < r, ∀ θ, IsBallTest p s θ →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : Set E) (T : E → E →L[ℂ] E), IsOpen N → closedBall p r ⊆ N →
        ContDiffOn ℝ 1 T N → IsClassicallyClosed N T → (∀ z v, 0 ≤ formValue (T z) v) →
        ∀ c : ℝ, (∀ i, ∫ z in closedBall p r, formValue (T z) (e i) ∂μ ≤ c) → 0 ≤ c →
        ∀ u, IsUnitLeviTest (closedBall p r) u →
          ∫ z, θ z * tracePair (leviMatrix e u z).adjugate (frameMatrix e (T z)) ∂μ ≤ M * c := by
  induction m with
  | zero =>
    intro e _ s _ θ hθ
    refine ⟨0, le_rfl, fun N T _ _ _ _ _ c _ _ u _ => ?_⟩
    simp [tracePair]
  | succ m ih =>
    intro e he s hs θ hθ
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      obtain ⟨B, hB⟩ := hθ.1.continuous.bounded_above_of_compact_support hθ.2.1
      refine ⟨max B 0, le_max_right _ _, fun N T hNo hN hT hcl hTp c hc hc0 u hu => ?_⟩
      have h1 (z : E) : tracePair (leviMatrix e u z).adjugate (frameMatrix e (T z)) =
          formValue (T z) (e 0) := by
        have h2 := inner_re_symm (𝕜 := ℂ) (T z (e 0)) (e 0)
        simp only [RCLike.re_to_complex] at h2
        rw [adjugate_fin_one]
        simp [tracePair, trace, frameMatrix, formValue, h2]
      simp only [h1]
      have hform : ContinuousOn (fun z => formValue (T z) (e 0)) N := by
        have hh := (realTwoForm_contDiffOn hT (e 0) (Complex.I • e 0)).continuousOn.const_mul
          (1 / 2 : ℝ)
        refine hh.congr fun z _ => ?_
        dsimp only
        rw [realTwoForm_j]
        ring
      have hθz (z : E) (hz : z ∉ closedBall p r) : θ z * formValue (T z) (e 0) = 0 := by
        have : z ∉ tsupport θ := fun h => hz (closedBall_subset_closedBall hs.le (hθ.2.2.1 h))
        simp [image_eq_zero_of_notMem_tsupport this]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hθz]
      have hK := isCompact_closedBall p r
      have hi := (hform.mono hN).integrableOn_compact (μ := μ) hK
      have hi2 := ((hθ.1.continuous.continuousOn.mul hform).mono hN).integrableOn_compact
        (μ := μ) hK
      calc _ ≤ ∫ z in closedBall p r, max B 0 * formValue (T z) (e 0) ∂μ := by
            apply integral_mono hi2 (hi.const_mul _)
            intro z
            exact mul_le_mul_of_nonneg_right
              ((le_abs_self _).trans ((hB z).trans (le_max_left _ _))) (hTp z _)
        _ ≤ _ := by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (hc 0) (le_max_right _ _)
    · obtain ⟨s₁, hs₁, γ, hγ, -, hγ1⟩ := exists_next_test p hr hs
      obtain ⟨K, hK0, hK⟩ := compact_levi_bound (hθ.1.of_le (by simp)) hθ.2.1
      choose M hM0 hM using fun i : Fin (m + 1) => ih _ (orthonormal_remove he i) s₁ hs₁ γ hγ
      refine ⟨K * ∑ i, M i, mul_nonneg hK0 (Finset.sum_nonneg fun i _ => hM0 i),
        fun N T hNo hN hT hcl hTp c hc hc0 u hu => ?_⟩
      have hsp := smoothLeviField_spec hu.1
      have hS : ContDiffOn ℝ 1 (smoothLeviField u) N :=
        (hsp.1.of_le (by simp)).contDiffOn
      have hScl : IsClassicallyClosed N (smoothLeviField u) := fun z _ => hsp.2.1 z (mem_univ z)
      let W : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
        fun z => mixAdj (leviMatrix e u z) (frameMatrix e (T z))
      have hW : IsCofactorField N e W := isCofactorField_mixAdj hNo hS hT hScl hcl e
      have hWp (z : E) (hz : z ∈ closedBall p r) : (W z).PosSemidef :=
        mixAdj_posSemidef (hu.leviMatrix_psd e hz) (frameMatrix_posSemidef e (hTp z))
      have h1 := levi_trace_bound (μ := μ) hW.continuousOn hN hWp he hs hθ hK0 hK
        (hγ.mono hs₁.le) hγ1 hu.1.continuous (fun z hz => (hu.2 z hz).1)
      have hsub : tsupport θ ⊆ closedBall p r :=
        hθ.2.2.1.trans (closedBall_subset_closedBall hs.le)
      -- the two functions meet inside the ball, where the field is Hermitian
      have h2 : ∫ z, θ z * tracePair (W z) (leviMatrix e u z) ∂μ =
          ∫ z, u z * tracePair (W z) (leviMatrix e θ z) ∂μ := by
        have a1 := hW.integration_by_parts (μ := μ) hNo (hθ.1.of_le (by simp)) hu.1
          (hθ.2.1.inter_right (isClosed_tsupport u)) (inter_subset_left.trans (hsub.trans hN))
        have a2 := hW.integration_by_parts (μ := μ) hNo (hu.1.of_le (by simp)) hθ.1
          (hθ.2.1.inter_left (isClosed_tsupport u)) (inter_subset_right.trans (hsub.trans hN))
        rw [a1.2.2, a2.2.2]
        congr 1
        apply integral_congr_ae
        filter_upwards with z
        by_cases hz : z ∈ tsupport θ
        · exact gradPair_symm (hWp z (hsub hz)).1 _ _
        · simp [gradPair, frameGrad_zero e hz]
      have h3 (z : E) : tracePair (W z) (leviMatrix e u z) =
          m * tracePair (leviMatrix e u z).adjugate (frameMatrix e (T z)) := by
        unfold tracePair
        rw [mixAdj_trace_mul]
        simp
      have h4 (z : E) : (W z).trace.re = ∑ i : Fin (m + 1),
          tracePair (leviMatrix (e ∘ i.succAbove) u z).adjugate
            (frameMatrix (e ∘ i.succAbove) (T z)) := by
        change (mixAdj _ _).trace.re = _
        rw [mixAdj_trace, Complex.re_sum]
        rfl
      have hTc : ContDiffOn ℝ 1 T N := hT
      have hTm {l : ℕ} (b : Fin l → E) : ContinuousOn (fun z => frameMatrix b (T z)) N := by
        apply continuousOn_pi.mpr
        intro k
        apply continuousOn_pi.mpr
        intro j
        exact (frameMatrix_entry_contDiffOn hTc b k j).continuousOn
      have h5 : ∫ z, γ z * (W z).trace.re ∂μ ≤ ∑ i, M i * c := by
        simp only [h4, Finset.mul_sum]
        rw [integral_finsetSum]
        · apply Finset.sum_le_sum
          intro i _
          exact hM i N T hNo hN hT hcl hTp c (fun j => hc _) hc0 u hu
        · intro i _
          exact weight_integrable hγ.1.continuous hγ.2.1
            ((hγ.2.2.1.trans (closedBall_subset_closedBall hs₁.le)).trans hN)
            (tracePair_continuousOn (cofactor_continuous hu.1 _).continuousOn (hTm _))
      have h6 : ∫ z, θ z * tracePair (W z) (leviMatrix e u z) ∂μ =
          m * ∫ z, θ z * tracePair (leviMatrix e u z).adjugate (frameMatrix e (T z)) ∂μ := by
        rw [← integral_const_mul]
        congr 1
        ext z
        rw [h3]
        ring
      have h7 : 0 ≤ ∫ z, θ z * tracePair (leviMatrix e u z).adjugate (frameMatrix e (T z)) ∂μ := by
        apply integral_nonneg
        intro z
        by_cases hz : z ∈ tsupport θ
        · exact mul_nonneg (hθ.2.2.2 z) (tracePair_nonneg (hu.cof_psd e (hsub hz))
            (frameMatrix_posSemidef e (hTp z)))
        · simp [image_eq_zero_of_notMem_tsupport hz]
      have h8 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h9 := mul_le_mul_of_nonneg_left h5 hK0
      have h10 := h1.2.2
      rw [← h2, h6] at h10
      rw [← Finset.sum_mul, ← mul_assoc] at h9
      nlinarith

end KahlerExtension
