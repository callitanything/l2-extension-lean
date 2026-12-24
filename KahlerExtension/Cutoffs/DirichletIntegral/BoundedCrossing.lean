module

public import KahlerExtension.Cutoffs.DirichletIntegral.DirectionalCut
public import KahlerExtension.Cutoffs.DirichletIntegral.SmallL1

/-!
# Pairings with bounded inputs across the defect

For a fixed bounded contraction in Lemma 3.4(b), the derivative
on the cutoff costs only a vanishing first absolute moment.
The derivative on the test is handled by dominated convergence.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D N : Set E} {g u : E → ℝ} {M : ℝ} {χ : ℕ → E → ℝ}

/-- Let N be open and bounded, u measurable and bounded, and g a C¹ function with compact support
in N. Along an energy cutoff sequence χₙ the integrals of u ∂ᵥ(χₙ g) converge to the integral of
u ∂ᵥ g. -/
theorem IsEnergyCutoffSequence.pairing_limit (hN : IsOpen N) (hb : Bornology.IsBounded N)
    (hχ : IsEnergyCutoffSequence D N χ)
    (hu : Measurable u) (hM : ∀ z, |u z| ≤ M)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (hs : tsupport g ⊆ N) (v : E) :
    Tendsto (fun n => (∫ z, u z * fderiv ℝ (χ n * g) z v ∂complexVolume E)) atTop
      (𝓝 (∫ z, u z * fderiv ℝ g z v ∂complexVolume E)) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let ν := (complexVolume E).restrict N
  have hNfin : complexVolume E N ≠ (∞ : ℝ≥0∞) :=
    ne_of_lt (lt_of_le_of_lt (measure_mono subset_closure) hb.isCompact_closure.measure_lt_top)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hNfin
  obtain ⟨G, hG⟩ := hg.continuous.bounded_above_of_compact_support hgc
  let Q : ℝ := max M 0 * max G 0
  have hM0 : ∀ z, ‖u z‖ ≤ max M 0 := by
    intro z
    rw [Real.norm_eq_abs]
    exact (hM z).trans (le_max_left _ _)
  have hG0 : ∀ z, ‖g z‖ ≤ max G 0 := fun z => (hG z).trans (le_max_left _ _)
  let d : ℕ → E → ℝ := fun n z => fderiv ℝ (χ n) z v
  let dg : E → ℝ := fun z => fderiv ℝ g z v
  have hdcont (n : ℕ) : Continuous (d n) :=
    (((hχ.1 n).1.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hdg : Continuous dg := (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdint (n : ℕ) : Integrable (d n) ν := by
    have hi : Integrable (d n) (complexVolume E) :=
      (hdcont n).integrable_of_hasCompactSupport ((hχ.1 n).2.1.fderiv_apply ℝ v)
    exact hi.integrableOn
  have hdsq (n : ℕ) : Integrable (fun z => (d n z) ^ 2) ν := by
    have hi : Integrable (fun z => (d n z) ^ 2) (complexVolume E) := by
      apply ((hdcont n).pow 2).continuousOn.integrableOn_compact (hχ.1 n).2.1 |>.integrable_of_forall_notMem_eq_zero
      intro z hz
      simp [d, fderiv_of_notMem_tsupport ℝ hz]
    exact hi.integrableOn
  have hL1 : Tendsto (fun n => ∫ z, |d n z| ∂ν) atTop (𝓝 0) :=
    tendsto_abs_of_sq_integral hdint hdsq (hχ.2.2 v)
  have hdgint : Integrable dg ν :=
    (hdg.integrable_of_hasCompactSupport (hgc.fderiv_apply ℝ v)).integrableOn
  have hdomint : Integrable (fun z => max M 0 * ‖dg z‖) ν := hdgint.norm.const_mul _
  have hstrong (n : ℕ) : AEStronglyMeasurable (fun z => u z * χ n z * dg z) ν :=
    (hu.aestronglyMeasurable.mul ((hχ.1 n).1.continuous.aestronglyMeasurable)).mul hdg.aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ z ∂ν, ‖u z * χ n z * dg z‖ ≤ max M 0 * ‖dg z‖ := by
    filter_upwards with z
    have hχz := (hχ.1 n).2.2.2 z
    have hc : ‖χ n z‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hχz.1]
      exact hχz.2
    rw [norm_mul, norm_mul]
    have hh := mul_le_mul (hM0 z) hc (norm_nonneg _) (le_max_right M 0)
    simp only [mul_one] at hh
    exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)
  have hlim : ∀ᵐ z ∂ν, Tendsto (fun n => u z * χ n z * dg z) atTop (𝓝 (u z * dg z)) := by
    filter_upwards [hχ.2.1] with z hz
    simpa using (hz.const_mul (u z)).mul_const (dg z)
  have hmain := tendsto_integral_of_dominated_convergence (fun z => max M 0 * ‖dg z‖)
    hstrong hdomint hdom hlim
  have herrpoint (n : ℕ) (z : E) : ‖u z * d n z * g z‖ ≤ Q * ‖d n z‖ := by
    rw [norm_mul, norm_mul]
    have hh := mul_le_mul (hM0 z) (hG0 z) (norm_nonneg _) (le_max_right M 0)
    calc
      _ = (‖u z‖ * ‖g z‖) * ‖d n z‖ := by ring
      _ ≤ Q * ‖d n z‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
  have herrint (n : ℕ) : Integrable (fun z => u z * d n z * g z) ν := by
    apply ((hdint n).norm.const_mul Q).mono'
    · exact (hu.aestronglyMeasurable.mul (hdcont n).aestronglyMeasurable).mul hg.continuous.aestronglyMeasurable
    · exact Filter.Eventually.of_forall (herrpoint n)
  have herrbound (n : ℕ) : ‖∫ z, u z * d n z * g z ∂ν‖ ≤ Q * ∫ z, |d n z| ∂ν := by
    calc
      _ ≤ ∫ z, ‖u z * d n z * g z‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ z, Q * |d n z| ∂ν := by
        apply integral_mono (herrint n).norm ((hdint n).abs.const_mul Q)
        intro z
        simpa only [Real.norm_eq_abs] using herrpoint n z
      _ = _ := integral_const_mul _ _
  have herr : Tendsto (fun n => ∫ z, u z * d n z * g z ∂ν) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
      (Filter.Eventually.of_forall herrbound)
    simpa using hL1.const_mul Q
  have hglobal (q : E → ℝ) (hq : ∀ z ∉ N, q z = 0) :
      (∫ z, q z ∂complexVolume E) = ∫ z, q z ∂ν := by
    dsimp [ν]
    rw [← integral_indicator hN.measurableSet]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ N <;> simp [hz, hq z]
  have hprod (n : ℕ) (z : E) : fderiv ℝ (χ n * g) z v = d n z * g z + χ n z * dg z := by
    rw [fderiv_mul ((hχ.1 n).1.differentiable (by simp) z) (hg.differentiable (by norm_num) z)]
    simp [d, dg, smul_eq_mul, mul_comm, add_comm]
  have heq (n : ℕ) : (∫ z, u z * fderiv ℝ (χ n * g) z v ∂complexVolume E) =
      (∫ z, u z * d n z * g z ∂ν) + ∫ z, u z * χ n z * dg z ∂ν := by
    rw [hglobal _ (by
      intro z hz
      have hz' : z ∉ tsupport g := fun hh => hz (hs hh)
      have hg0 := image_eq_zero_of_notMem_tsupport hz'
      have hgd0 := fderiv_of_notMem_tsupport ℝ hz'
      simp [hprod, dg, hg0, hgd0])]
    have hi : Integrable (fun z => u z * χ n z * dg z) ν :=
      hdomint.mono' (hstrong n) (hdom n)
    rw [← integral_add (herrint n) hi]
    apply integral_congr_ae
    filter_upwards with z
    rw [hprod]
    ring
  have heq0 : (∫ z, u z * fderiv ℝ g z v ∂complexVolume E) =
      ∫ z, u z * dg z ∂ν := by
    apply hglobal
    intro z hz
    have hz' : z ∉ tsupport g := fun hh => hz (hs hh)
    simp [fderiv_of_notMem_tsupport ℝ hz']
  simp_rw [heq]
  rw [heq0]
  simpa using herr.add hmain

end KahlerExtension
