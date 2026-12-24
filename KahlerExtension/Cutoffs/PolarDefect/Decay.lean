module

public import KahlerExtension.Foundations.MongeAmpere.Mass
public import KahlerExtension.Foundations.Current.SmoothCurrent
public import KahlerExtension.Cutoffs.PolarDefect.MassFatou
public import KahlerExtension.Foundations.Averages.KernelMass
public import KahlerExtension.Cutoffs.PolarDefect.CutoffError

/-!
# Uniform decay of the mass near the defect

Equation (3.2) of Lemma 3.3 for smooth tests, uniformly in the test. The
mass of the zero extension against the cofactor matrix is bounded by
smoothing the closed field. The induction runs over the length of the frame.
-/

@[expose] public section

noncomputable section

open Set Matrix Finset Filter Topology MeasureTheory Metric
open scoped ContDiff InnerProductSpace ComplexOrder ComplexConjugate

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {D U : Set E} {A : E → E →L[ℂ] E} {m : ℕ} {θ : E → ℝ} {p : E} {r s R : ℝ}

/-- A uniform bound for the mass of a field against the cofactor matrices of all tests. -/
def HasBoundedCofactorMass (μ : Measure E) (D : Set E) (A : E → E →L[ℂ] E) (p : E) (r : ℝ) : Prop :=
  ∀ m : ℕ, ∀ e : Fin m → E, Orthonormal ℂ e → ∀ s < r, ∀ θ, IsBallTest p s θ →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u, IsUnitLeviTest (closedBall p r) u →
      IntegrableOn (fun z => θ z * tracePair (leviMatrix e u z).adjugate (frameMatrix e (A z))) D μ ∧
      ∫ z in D, θ z * tracePair (leviMatrix e u z).adjugate (frameMatrix e (A z)) ∂μ ≤ M

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- If the real two-forms of the operators Bₙ converge to that of T on every pair of vectors,
their Hermitian matrices on any fixed frame converge to the matrix of T. -/
theorem frameMatrix_tendsto {B : ℕ → E →L[ℂ] E} {T : E →L[ℂ] E} (e : Fin m → E)
    (h : ∀ v w, Tendsto (fun n => realTwoForm (B n) v w) atTop (𝓝 (realTwoForm T v w))) :
    Tendsto (fun n => frameMatrix e (B n)) atTop (𝓝 (frameMatrix e T)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_pi_nhds.mpr
  intro k
  simp only [frameMatrix_apply]
  have h1 (v w : E) : Tendsto (fun n => ((realTwoForm (B n) v w : ℝ) : ℂ)) atTop
      (𝓝 ((realTwoForm T v w : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (h v w)
  exact ((h1 _ _).add (tendsto_const_nhds.mul (h1 _ _))).div_const 2

/-- The real part of the trace of C B depends continuously on the matrix B. -/
theorem tracePair_continuous_right (C : Matrix (Fin m) (Fin m) ℂ) :
    Continuous (fun B : Matrix (Fin m) (Fin m) ℂ => tracePair C B) :=
  Complex.continuous_re.comp (continuous_const.matrix_mul continuous_id).matrix_trace

/-- The mass bound for the zero extension of a smooth closed field. -/
theorem zero_extension_mass
    (hi : ∀ a b : E, IntegrableOn (fun z => realTwoForm (A z) a b) (U ∩ D) μ)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      ∀ a b c, exteriorTest μ D A f a b c = 0)
    (hU : IsOpen U) (hD : IsOpen D) (hA : ContinuousOn A D)
    (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v)
    (hr : 0 < r) (hrR : r < R) (hR : closedBall p R ⊆ U) :
    HasBoundedCofactorMass μ D A p r := by
  intro m e he s hs θ hθ
  let t := (R - r) / 2
  have ht : 0 < t := by dsimp [t]; linarith
  let N := ball p (r + t)
  have hN : ∀ x ∈ N, closedBall x t ⊆ U := by
    intro x hx y hy
    apply hR
    have h1 : dist x p < r + t := hx
    have h2 : dist y x ≤ t := hy
    have h3 := dist_triangle y x p
    change dist y p ≤ R
    dsimp [t] at h1 h2
    linarith
  have hBN : closedBall p r ⊆ N := closedBall_subset_ball (by linarith)
  have hBU : closedBall p r ⊆ U := (closedBall_subset_closedBall hrR.le).trans hR
  obtain ⟨B, ρ, K, hB, hlim⟩ := exists_closed_approximations hi h hU hD hA hp ht hN
  obtain ⟨M, hM0, hM⟩ := closed_mass_bound μ p hr m e he s hs θ hθ
  let c : ℝ := ∑ i, ∫ z, localDiagonal U D A (e i) z ∂μ
  have hdi (v : E) : Integrable (localDiagonal U D A v) μ := diagonal_integrable hi hU hD v
  have hd0 (v z : E) : 0 ≤ localDiagonal U D A v z := by
    unfold localDiagonal
    exact indicator_nonneg (fun y (hy : y ∈ U ∩ D) => hp y hy.2 v) z
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun i _ => integral_nonneg (hd0 (e i))
  have hBc (n : ℕ) (i : Fin m) : ∫ z in closedBall p r, formValue (B n z) (e i) ∂μ ≤ c := by
    have hform := (hB n).2.2.2.2.2
    have hker := (hB n).2.2.2.2.1
    simp only [hform]
    have h1 := hker.mass (hdi (e i))
    have h2 : 0 ≤ᵐ[μ] fun z => slide μ (localDiagonal U D A (e i)) (K n) z := by
      filter_upwards with z
      rw [← hform]
      exact (hB n).2.2.1 z _
    calc _ ≤ ∫ z, slide μ (localDiagonal U D A (e i)) (K n) z ∂μ := setIntegral_le_integral h1.1 h2
      _ = _ := h1.2
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∫ z, localDiagonal U D A (e i) z ∂μ)
          (fun i _ => integral_nonneg (hd0 (e i))) (mem_univ i)
  refine ⟨M * c, mul_nonneg hM0 hc0, fun u hu => ?_⟩
  have hsub : tsupport θ ⊆ closedBall p r :=
    hθ.2.2.1.trans (closedBall_subset_closedBall hs.le)
  apply integral_fatou_core hD.measurableSet
    (v := fun n z => θ z * tracePair (leviMatrix e u z).adjugate (frameMatrix e (B n z)))
  · intro n
    apply weight_integrable (N := univ) hθ.1.continuous hθ.2.1 (subset_univ _)
    apply tracePair_continuousOn (cofactor_continuous hu.1 e).continuousOn
    apply continuousOn_pi.mpr
    intro k
    apply continuousOn_pi.mpr
    intro j
    exact (frameMatrix_entry_contDiffOn ((hB n).1.of_le (by simp)).contDiffOn e k j).continuousOn
  · intro n z
    by_cases hz : z ∈ tsupport θ
    · exact mul_nonneg (hθ.2.2.2 z) (tracePair_nonneg (hu.cof_psd e (hsub hz))
        (frameMatrix_posSemidef e ((hB n).2.2.1 z)))
    · simp [image_eq_zero_of_notMem_tsupport hz]
  · intro n
    exact hM N (B n) isOpen_ball hBN ((hB n).1.of_le (by simp)).contDiffOn (hB n).2.1
      (hB n).2.2.1 c (hBc n) hc0 u hu
  · intro z hz
    by_cases hzθ : z ∈ tsupport θ
    · have h1 := frameMatrix_tendsto e (hlim z ⟨hBU (hsub hzθ), hz⟩)
      exact (((tracePair_continuous_right _).tendsto _).comp h1).const_mul (θ z)
    · simp [image_eq_zero_of_notMem_tsupport hzθ]

omit [FiniteDimensional ℂ E] in
/-- The tested volume near the defect tends to zero. -/
theorem cutoff_volume_tendsto (hθ : IsBallTest p s θ) (hz : μ (closedBall p s \ D) = 0)
    {η : ℕ → E → ℝ} (hη : ∀ n, IsSmoothCutoff D A n (η n))
    (hl : ∀ x ∈ D, ∀ᶠ n in atTop, η n x = 1) :
    Tendsto (fun n => ∫ z, θ z * (1 - η n z) ∂μ) atTop (𝓝 0) := by
  have h0 : ∫ _z : E, (0 : ℝ) ∂μ = 0 := by simp
  rw [← h0]
  apply tendsto_integral_of_dominated_convergence θ
  · intro n
    exact (hθ.1.continuous.mul
      (continuous_const.sub (hη n).1.continuous)).aestronglyMeasurable
  · exact hθ.1.continuous.integrable_of_hasCompactSupport hθ.2.1
  · intro n
    filter_upwards with z
    have h1 := (hη n).2.2.2.1 z
    have h2 := hθ.2.2.2 z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h2 (by linarith [h1.2]))]
    nlinarith [h1.1]
  · have hbad : ∀ᵐ z ∂μ, z ∉ closedBall p s \ D := by
      rw [ae_iff]
      simp only [not_not]
      exact hz
    filter_upwards [hbad] with z hz
    by_cases hzD : z ∈ D
    · apply tendsto_const_nhds.congr'
      filter_upwards [hl z hzD] with n hn
      simp [hn]
    · have : z ∉ tsupport θ := fun h => hz ⟨hθ.2.2.1 h, hzD⟩
      simp [image_eq_zero_of_notMem_tsupport this]

/-- Equation (3.2), uniformly over all smooth tests. -/
theorem frameMA_decay (hD : IsOpen D) (hr : 0 < r)
    (hz : μ (closedBall p r \ D) = 0) (hmass : HasBoundedCofactorMass μ D A p r)
    {η : ℕ → E → ℝ} (hη : ∀ n, IsSmoothCutoff D A n (η n))
    (hl : ∀ x ∈ D, ∀ᶠ n in atTop, η n x = 1) (m : ℕ) :
    ∀ e : Fin m → E, Orthonormal ℂ e → ∀ s < r, ∀ θ, IsBallTest p s θ → ∀ d : ℝ, 0 < d →
      ∀ᶠ n in atTop, ∀ u, IsUnitLeviTest (closedBall p r) u →
        ∫ z, θ z * (1 - η n z) * frameMA e u z ∂μ < d := by
  induction m with
  | zero =>
    intro e _ s hs θ hθ d hd
    have h1 := cutoff_volume_tendsto hθ
      (measure_mono_null (sdiff_subset_sdiff_left (closedBall_subset_closedBall hs.le)) hz) hη hl
    filter_upwards [h1.eventually (eventually_lt_nhds hd)] with n hn u _
    simpa [frameMA] using hn
  | succ m ih =>
    intro e he s hs θ hθ d hd
    obtain ⟨s₁, hs₁, γ, hγ, -, hγ1⟩ := exists_next_test p hr hs
    obtain ⟨K, hK0, hK⟩ := compact_dz_bound (hθ.1.of_le (by simp)) hθ.2.1
    obtain ⟨M, hM0, hM⟩ := frame_energy_bound μ p hr e he hs₁ hγ
    obtain ⟨M', hM'0, hM'⟩ := frame_energy_bound μ p hr e he hs hθ
    obtain ⟨Q, hQ0, hQ⟩ := hmass (m + 1) e he s hs θ hθ
    -- the weight of the energy terms
    let t : ℝ := d / (4 * (M + M' + 1))
    have ht : 0 < t := by dsimp [t]; positivity
    have htM : t * (M + M') < d / 2 := by
      have hpos : 0 < M + M' + 1 := by positivity
      have h1 : t * (M + M' + 1) = d / 4 := by dsimp [t]; field_simp
      nlinarith
    let a : ℝ := (4 * t)⁻¹
    have ha : 0 < a := by dsimp [a]; positivity
    -- the lower order terms
    let d₁ : ℝ := d / (4 * (a * (K + 1) * (m + 1)))
    have hd₁ : 0 < d₁ := by dsimp [d₁]; positivity
    have hsmall : ∀ᶠ n in atTop, ∀ i : Fin (m + 1), ∀ u, IsUnitLeviTest (closedBall p r) u →
        ∫ z, γ z * (1 - η n z) * frameMA (e ∘ i.succAbove) u z ∂μ < d₁ :=
      eventually_all.mpr fun i => ih _ (orthonormal_remove he i) s₁ hs₁ γ hγ d₁ hd₁
    have hpow : ∀ᶠ n : ℕ in atTop, a * (((4 : ℝ) ^ n)⁻¹ * Q) < d / 4 := by
      have h1 : Tendsto (fun n : ℕ => ((4 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
        have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 4⁻¹ by norm_num)
          (show (4 : ℝ)⁻¹ < 1 by norm_num)
        simpa only [inv_pow] using hh
      have h2 : Tendsto (fun n : ℕ => a * (((4 : ℝ) ^ n)⁻¹ * Q)) atTop (𝓝 0) := by
        simpa using (h1.mul_const Q).const_mul a
      exact h2.eventually (eventually_lt_nhds (by positivity))
    filter_upwards [hsmall, hpow] with n hn hpn u hu
    let C : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun z => (leviMatrix e u z).adjugate
    have hf : IsCofactorField univ e C := cofactor_field hu.1 e
    have hCc : ContinuousOn C univ := hf.continuousOn
    have hηC := (hη n).1
    have hη1 := (hη n).2.2.2.1
    have hsub : tsupport θ ⊆ closedBall p r :=
      hθ.2.2.1.trans (closedBall_subset_closedBall hs.le)
    let f : E → ℝ := fun z => θ z * (1 - η n z)
    have hfC : ContDiff ℝ ∞ f := hθ.1.mul (contDiff_const.sub hηC)
    have hfc : HasCompactSupport f := hθ.2.1.mul_right
    have hst := hf.integration_by_parts (μ := μ) (f := f) isOpen_univ (hfC.of_le (by simp)) hu.1
      (hfc.inter_right (isClosed_tsupport u)) (subset_univ _)
    simp only [C, tracePair_cofactor] at hst
    have hgu : Continuous (frameGrad e u) := frameGrad_continuous (hu.1.of_le (by simp)) e
    -- integrable majorants
    let X₁ : E → ℝ := fun z => γ z * gradPair (C z) (frameGrad e u z) (frameGrad e u z)
    let X₂ : E → ℝ := fun z => θ z * gradPair (C z) (frameGrad e u z) (frameGrad e u z)
    let X₃ : E → ℝ := fun z => γ z * (1 - η n z) * (C z).trace.re
    let X₄ : E → ℝ := D.indicator (fun z => θ z * tracePair (C z) (frameMatrix e (A z)))
    have hX₁ : Integrable X₁ μ ∧ ∫ z, X₁ z ∂μ ≤ M := hM u hu
    have hX₂ : Integrable X₂ μ ∧ ∫ z, X₂ z ∂μ ≤ M' := hM' u hu
    have hDm : MeasurableSet D := hD.measurableSet
    have hX₄ : Integrable X₄ μ ∧ ∫ z, X₄ z ∂μ ≤ Q := by
      have h1 := hQ u hu
      refine ⟨(integrable_indicator_iff hDm).mpr h1.1, ?_⟩
      rw [integral_indicator hDm]
      exact h1.2
    have hγη : Continuous (fun z => γ z * (1 - η n z)) :=
      hγ.1.continuous.mul (continuous_const.sub hηC.continuous)
    have hγηc : HasCompactSupport (fun z => γ z * (1 - η n z)) := hγ.2.1.mul_right
    have hX₃i : Integrable X₃ μ :=
      weight_integrable hγη hγηc (subset_univ _) (trace_continuousOn hCc)
    have hX₃ : ∫ z, X₃ z ∂μ ≤ (m + 1) * d₁ := by
      have h1 : ∫ z, X₃ z ∂μ = ∑ i : Fin (m + 1),
          ∫ z, γ z * (1 - η n z) * frameMA (e ∘ i.succAbove) u z ∂μ := by
        simp only [X₃, C, cofactor_trace, Finset.mul_sum]
        exact integral_finsetSum _ fun i _ => weight_integrable hγη hγηc (subset_univ _)
          (frameMA_continuous hu.1 _).continuousOn
      rw [h1]
      calc _ ≤ ∑ _i : Fin (m + 1), d₁ := Finset.sum_le_sum fun i _ => (hn i u hu).le
        _ = _ := by simp
    have hdf (z : E) : frameGrad e f z = ((1 - η n z : ℝ) : ℂ) • frameGrad e θ z +
        ((-θ z : ℝ) : ℂ) • frameGrad e (η n) z := by
      have h1 : HasFDerivAt θ (fderiv ℝ θ z) z := (hθ.1.differentiable (by simp) z).hasFDerivAt
      have h2 : HasFDerivAt (η n) (fderiv ℝ (η n) z) z :=
        (hηC.differentiable (by simp) z).hasFDerivAt
      have h3 : fderiv ℝ f z = θ z • (-fderiv ℝ (η n) z) + (1 - η n z) • fderiv ℝ θ z :=
        (h1.mul (h2.const_sub 1)).fderiv
      ext j
      simp only [frameGrad, dzPart, h3, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      simp
      ring
    have hpoint (z : E) : - gradPair (C z) (frameGrad e f z) (frameGrad e u z) ≤
        t * (X₁ z + X₂ z) + a * (K * X₃ z + ((4 : ℝ) ^ n)⁻¹ * X₄ z) := by
      by_cases hzθ : z ∈ tsupport θ
      · have hzr := hsub hzθ
        have hCp : (C z).PosSemidef := hu.cof_psd e hzr
        have hγz : γ z = 1 := hγ1 z (hθ.2.2.1 hzθ)
        have hη2 := hη1 z
        have hθ0 := hθ.2.2.2 z
        rw [hdf, gradPair_add_left, gradPair_smul_left, gradPair_smul_left]
        have a1 := gradPair_le hCp (frameGrad e θ z) (frameGrad e u z) ht
        have a2 := gradPair_le hCp (frameGrad e (η n) z) (frameGrad e u z) ht
        have a3 := gradPair_le_norm hCp he (hK z)
        have a4 : θ z * gradPair (C z) (frameGrad e (η n) z) (frameGrad e (η n) z) ≤
            ((4 : ℝ) ^ n)⁻¹ * X₄ z := by
          by_cases hzD : z ∈ D
          · have h1 := gradPair_le_form hCp e ((hη n).2.2.2.2 z hzD)
            simp only [X₄, indicator_of_mem hzD]
            have h2 := mul_le_mul_of_nonneg_left h1 hθ0
            linarith
          · have h1 : z ∉ tsupport (η n) := fun h => hzD ((hη n).2.2.1 h)
            simp [X₄, indicator_of_notMem hzD, frameGrad_zero e h1, gradPair]
        have a5 := gradPair_nonneg hCp (frameGrad e u z)
        have a6 := abs_le.mp a1
        have a7 := abs_le.mp a2
        have b0 : 0 ≤ 1 - η n z := by linarith [hη2.2]
        have b1 : -((1 - η n z) * gradPair (C z) (frameGrad e θ z) (frameGrad e u z)) ≤
            t * X₁ z + a * (K * X₃ z) := by
          have c1 : -((1 - η n z) * gradPair (C z) (frameGrad e θ z) (frameGrad e u z)) ≤
              (1 - η n z) * (t * gradPair (C z) (frameGrad e u z) (frameGrad e u z) +
                a * (K * (C z).trace.re)) := by
            have c2 : -gradPair (C z) (frameGrad e θ z) (frameGrad e u z) ≤
                t * gradPair (C z) (frameGrad e u z) (frameGrad e u z) +
                  a * (K * (C z).trace.re) := by
              have := mul_le_mul_of_nonneg_left a3 ha.le
              linarith [a6.1]
            have := mul_le_mul_of_nonneg_left c2 b0
            linarith
          have c3 : (1 - η n z) * (t * gradPair (C z) (frameGrad e u z) (frameGrad e u z)) ≤
              t * gradPair (C z) (frameGrad e u z) (frameGrad e u z) :=
            mul_le_of_le_one_left (mul_nonneg ht.le a5) (by linarith [hη2.1])
          simp only [X₁, X₃, hγz, one_mul]
          linarith
        have b2 : -(-θ z * gradPair (C z) (frameGrad e (η n) z) (frameGrad e u z)) ≤
            t * X₂ z + a * (((4 : ℝ) ^ n)⁻¹ * X₄ z) := by
          have c1 := mul_le_mul_of_nonneg_left a7.2 hθ0
          have c2 := mul_le_mul_of_nonneg_left a4 ha.le
          simp only [X₂]
          linarith
        linarith
      · have h1 : z ∉ tsupport f := fun h => hzθ (tsupport_mul_subset_left h)
        have h2 : gradPair (C z) (frameGrad e f z) (frameGrad e u z) = 0 := by
          simp [frameGrad_zero e h1, gradPair]
        have h3 : X₂ z = 0 := by simp [X₂, image_eq_zero_of_notMem_tsupport hzθ]
        have h4 : X₄ z = 0 := by simp [X₄, image_eq_zero_of_notMem_tsupport hzθ]
        rw [h2, h3, h4]
        by_cases hzr : z ∈ closedBall p r
        · have hCp : (C z).PosSemidef := hu.cof_psd e hzr
          have h5 : 0 ≤ X₁ z := mul_nonneg (hγ.2.2.2 z) (gradPair_nonneg hCp _)
          have h6 : 0 ≤ X₃ z := mul_nonneg (mul_nonneg (hγ.2.2.2 z) (by linarith [(hη1 z).2]))
            (trace_re_nonneg hCp)
          have : 0 ≤ t * X₁ z + a * (K * X₃ z) := by positivity
          linarith
        · have h5 : z ∉ tsupport γ := fun h =>
            hzr (closedBall_subset_closedBall hs₁.le (hγ.2.2.1 h))
          simp [X₁, X₃, image_eq_zero_of_notMem_tsupport h5]
    have hfinal := integral_mono hst.2.1.neg
      (((hX₁.1.add hX₂.1).const_mul t).add
        (((hX₃i.const_mul K).add (hX₄.1.const_mul (((4 : ℝ) ^ n)⁻¹))).const_mul a)) hpoint
    have hsplit : ∫ z, (t * (X₁ z + X₂ z) + a * (K * X₃ z + ((4 : ℝ) ^ n)⁻¹ * X₄ z)) ∂μ =
        t * (∫ z, X₁ z ∂μ + ∫ z, X₂ z ∂μ) +
          a * (K * ∫ z, X₃ z ∂μ + ((4 : ℝ) ^ n)⁻¹ * ∫ z, X₄ z ∂μ) := by
      have i1 : Integrable (fun z => t * (X₁ z + X₂ z)) μ := (hX₁.1.add hX₂.1).const_mul t
      have i2 : Integrable (fun z => a * (K * X₃ z + ((4 : ℝ) ^ n)⁻¹ * X₄ z)) μ :=
        ((hX₃i.const_mul K).add (hX₄.1.const_mul (((4 : ℝ) ^ n)⁻¹))).const_mul a
      rw [integral_add i1 i2,
        integral_const_mul, integral_const_mul, integral_add hX₁.1 hX₂.1,
        integral_add (hX₃i.const_mul K) (hX₄.1.const_mul _), integral_const_mul,
        integral_const_mul]
    have h4n : (0 : ℝ) ≤ ((4 : ℝ) ^ n)⁻¹ := by positivity
    have e1 : t * (∫ z, X₁ z ∂μ + ∫ z, X₂ z ∂μ) ≤ t * (M + M') :=
      mul_le_mul_of_nonneg_left (add_le_add hX₁.2 hX₂.2) ht.le
    have e2 : a * (K * ∫ z, X₃ z ∂μ) ≤ d / 4 := by
      have h1 : K * ∫ z, X₃ z ∂μ ≤ (K + 1) * ((m + 1) * d₁) := by
        have h2 : 0 ≤ (m + 1 : ℝ) * d₁ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hX₃ hK0]
      have h3 : a * ((K + 1) * ((m + 1) * d₁)) = d / 4 := by
        dsimp [d₁]
        have : a * (K + 1) * ((m : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      rw [← h3]
      exact mul_le_mul_of_nonneg_left h1 ha.le
    have e3 : a * (((4 : ℝ) ^ n)⁻¹ * ∫ z, X₄ z ∂μ) < d / 4 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX₄.2 h4n) ha.le) hpn
    have h5 : ∫ z, f z * (((m + 1 : ℕ) : ℝ) * frameMA e u z) ∂μ < d := by
      rw [hst.2.2, ← integral_neg]
      calc _ ≤ _ := hfinal
        _ = _ := hsplit
        _ < d := by linarith
    have h6 : ∫ z, f z * (((m + 1 : ℕ) : ℝ) * frameMA e u z) ∂μ =
        ((m + 1 : ℕ) : ℝ) * ∫ z, f z * frameMA e u z ∂μ := by
      rw [← integral_const_mul]
      congr 1
      ext z
      ring
    have h7 : 0 ≤ ∫ z, f z * frameMA e u z ∂μ := by
      apply integral_nonneg
      intro z
      by_cases hz : z ∈ tsupport θ
      · exact mul_nonneg (mul_nonneg (hθ.2.2.2 z) (by linarith [(hη1 z).2]))
          (hu.frameMA_nonneg e (hsub hz))
      · simp [f, image_eq_zero_of_notMem_tsupport hz]
    have h8 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    rw [h6] at h5
    change ∫ z, f z * frameMA e u z ∂μ < d
    nlinarith

end KahlerExtension
