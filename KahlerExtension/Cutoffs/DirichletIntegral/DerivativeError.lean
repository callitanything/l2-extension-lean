module

public import KahlerExtension.Cutoffs.DirichletIntegral.DirectionalCut

/-!
# Squared derivative of a cutoff error

To extend the sign of the distributional Levi form in Lemma 3.4(b),
apply the directional estimate to a first derivative of this error.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D N : Set E} {g : E → ℝ} {χ : ℕ → E → ℝ}

/-- For a C¹ function g with compact support in the open set N and an energy cutoff sequence χₙ,
the integrals of (∂ᵥ(χₙ g - g))² tend to zero. -/
theorem IsEnergyCutoffSequence.deriv_error (hN : IsOpen N)
    (hχ : IsEnergyCutoffSequence D N χ) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (hs : tsupport g ⊆ N) (v : E) :
    Tendsto (fun n => ∫ z, (fderiv ℝ (χ n * g - g) z v) ^ 2 ∂complexVolume E)
      atTop (𝓝 0) := by
  let d : E → ℝ := fun z => fderiv ℝ g z v
  let e : ℕ → E → ℝ := fun n z => fderiv ℝ (χ n * g - g) z v
  let A : ℕ → E → ℝ := fun n z => ((χ n z - 1) * d z) ^ 2
  have hd : Continuous d := (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hd0 (z : E) (hz : z ∉ tsupport g) : d z = 0 := by
    dsimp [d]
    simp [fderiv_of_notMem_tsupport ℝ hz]
  have hg0 (z : E) (hz : z ∉ tsupport g) : g z = 0 := image_eq_zero_of_notMem_tsupport hz
  have hci (k : E → ℝ) (hk : Continuous k) (hk0 : ∀ z ∉ tsupport g, k z = 0) :
      Integrable k (complexVolume E) :=
    (hk.continuousOn.integrableOn_compact hgc).integrable_of_forall_notMem_eq_zero hk0
  have hder (n : ℕ) (z : E) : e n z = (χ n z - 1) * d z + g z * fderiv ℝ (χ n) z v := by
    dsimp [e, d]
    rw [fderiv_sub ((hχ.1 n).1.differentiable (by simp) z |>.mul (hg.differentiable (by norm_num) z))
      (hg.differentiable (by norm_num) z),
      fderiv_mul ((hχ.1 n).1.differentiable (by simp) z) (hg.differentiable (by norm_num) z)]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  have hAcont (n : ℕ) : Continuous (A n) := by
    dsimp [A]
    exact (((hχ.1 n).1.continuous.sub continuous_const).mul hd).pow 2
  have hEcont (n : ℕ) : Continuous (fun z => e n z ^ 2) := by
    have hh : ContDiff ℝ 1 (χ n * g - g) :=
      (((hχ.1 n).1.of_le (by simp)).mul hg).sub hg
    exact ((hh.continuous_fderiv (by norm_num)).clm_apply continuous_const).pow 2
  have hAi (n : ℕ) : Integrable (A n) (complexVolume E) := by
    apply hci _ (hAcont n)
    intro z hz
    simp [A, hd0 z hz]
  have hEi (n : ℕ) : Integrable (fun z => e n z ^ 2) (complexVolume E) := by
    apply hci _ (hEcont n)
    intro z hz
    rw [hder]
    simp [hd0 z hz, hg0 z hz]
  have hdi : Integrable (fun z => d z ^ 2) (complexVolume E) := by
    apply hci _ (hd.pow 2)
    intro z hz
    simp [hd0 z hz]
  have hA_lim : Tendsto (fun n => ∫ z in N, A n z ∂complexVolume E) atTop (𝓝 0) := by
    have hstrong (n : ℕ) : AEStronglyMeasurable (A n) ((complexVolume E).restrict N) :=
      (hAcont n).aestronglyMeasurable
    have hdom (n : ℕ) : ∀ᵐ z ∂(complexVolume E).restrict N, ‖A n z‖ ≤ d z ^ 2 := by
      filter_upwards [] with z
      have hbounds := (hχ.1 n).2.2.2 z
      have hsq : (χ n z - 1) ^ 2 ≤ 1 := by nlinarith [hbounds.1, hbounds.2, sq_nonneg (χ n z)]
      have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg (d z))
      change ‖((χ n z - 1) * d z) ^ 2‖ ≤ d z ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      simpa using hm
    have hlim : ∀ᵐ z ∂(complexVolume E).restrict N,
        Tendsto (fun n => A n z) atTop (𝓝 ((fun _ : E => (0 : ℝ)) z)) := by
      filter_upwards [hχ.2.1, ae_restrict_mem hN.measurableSet] with z hz _
      have hh := (hz.sub_const 1).mul_const (d z)
      simpa [A] using hh.pow 2
    have hh := tendsto_integral_of_dominated_convergence (fun z => d z ^ 2)
      (fun n => hstrong n) hdi.integrableOn hdom hlim
    simpa using hh
  obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hgc
  have hCg : ∀ z, |g z| ≤ |C| := by
    intro z
    have hh := hC z
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (le_abs_self C)
  have hterm_lim : Tendsto (fun n => 2 * (∫ z in N, A n z ∂complexVolume E) +
      (2 * |C| ^ 2) * (∫ z in N, (fderiv ℝ (χ n) z v) ^ 2 ∂complexVolume E))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hA_lim.const_mul 2).add ((hχ.2.2 v).const_mul (2 * |C| ^ 2))
  have heq (n : ℕ) : (∫ z, e n z ^ 2 ∂complexVolume E) =
      ∫ z in N, e n z ^ 2 ∂complexVolume E := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hz' : z ∉ tsupport g := fun hh => hz (hs hh)
    rw [hder]
    simp [hd0 z hz', hg0 z hz']
  change Tendsto (fun n => ∫ z, e n z ^ 2 ∂complexVolume E) atTop (𝓝 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hterm_lim
  · intro n
    exact integral_nonneg fun z => sq_nonneg _
  · intro n
    change (∫ z, e n z ^ 2 ∂complexVolume E) ≤
      2 * (∫ z in N, A n z ∂complexVolume E) +
      (2 * |C| ^ 2) * (∫ z in N, (fderiv ℝ (χ n) z v) ^ 2 ∂complexVolume E)
    rw [heq n]
    have hχd : Continuous (fun z => fderiv ℝ (χ n) z v) :=
      ((hχ.1 n).1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hχi : IntegrableOn (fun z => (fderiv ℝ (χ n) z v) ^ 2) N (complexVolume E) := by
      have hχc := (hχ.1 n).2.1
      have hi : Integrable (fun z => (fderiv ℝ (χ n) z v) ^ 2) (complexVolume E) := by
        apply ((hχd.pow 2).continuousOn.integrableOn_compact hχc).integrable_of_forall_notMem_eq_zero
        intro z hz
        simp [fderiv_of_notMem_tsupport ℝ hz]
      exact hi.integrableOn
    have hbound : ∀ᵐ z ∂(complexVolume E).restrict N,
        e n z ^ 2 ≤ 2 * A n z + (2 * |C| ^ 2) * (fderiv ℝ (χ n) z v) ^ 2 := by
      filter_upwards [] with z
      rw [hder]
      dsimp [A]
      have hg2 : g z ^ 2 ≤ |C| ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (g z)) (abs_nonneg C)).2 (hCg z)
      have hm := mul_le_mul_of_nonneg_right hg2 (sq_nonneg (fderiv ℝ (χ n) z v))
      nlinarith [sq_nonneg ((χ n z - 1) * d z - g z * fderiv ℝ (χ n) z v)]
    have hi := integral_mono_ae (hEi n).integrableOn
      (((hAi n).integrableOn.const_mul 2).add (hχi.const_mul (2 * |C| ^ 2))) hbound
    change (∫ z in N, e n z ^ 2 ∂complexVolume E) ≤
      ∫ z in N, 2 * A n z + (2 * |C| ^ 2) * (fderiv ℝ (χ n) z v) ^ 2 ∂complexVolume E at hi
    rw [integral_add ((hAi n).integrableOn.const_mul 2) (hχi.const_mul (2 * |C| ^ 2)),
      integral_const_mul, integral_const_mul] at hi
    exact hi

end KahlerExtension
