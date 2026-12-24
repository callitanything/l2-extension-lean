module

public import KahlerExtension.Cutoffs.Smooth.Defs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Vanishing error on a compact core

The unweighted error for Lemma 3.3 on a plane converges to
zero by nullity and pointwise plateau convergence. The compact
support is kept fixed as the plateaus grow.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  [BorelSpace E] {D F : Set E} {T : E → E →L[ℂ] E} {θ : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Let F be compact with F \ D null, and let ηₙ be cutoffs as in Lemma 3.1(a) that are
eventually one at each point of D. Then the integrals of (1 - ηₙ)² over F tend to zero. -/
theorem cutoff_error_tendsto (hF : IsCompact F) (hz : μ (F \ D) = 0)
    {η : ℕ → E → ℝ} (hη : ∀ n, IsSmoothCutoff D T n (η n))
    (hl : ∀ x ∈ D, ∀ᶠ n in atTop, η n x = 1) :
    Tendsto (fun n => ∫ z in F, (1 - η n z) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun z => (1 - η n z) ^ 2) (μ.restrict F) :=
    ((continuous_const.sub (hη n).1.continuous).pow 2).aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ z ∂μ.restrict F, ‖(1 - η n z) ^ 2‖ ≤ (1 : ℝ) := by
    filter_upwards [] with z
    have hh := (hη n).2.2.2.1 z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hh.1, hh.2, sq_nonneg (η n z)]
  have haed : ∀ᵐ z ∂μ.restrict F, z ∈ D := by
    have hbad : ∀ᵐ z ∂μ, z ∉ F \ D := ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hz)
    filter_upwards [ae_restrict_of_ae hbad, ae_restrict_mem hF.measurableSet] with z hbad hzF
    by_contra hzD
    exact hbad ⟨hzF, hzD⟩
  have hlim : ∀ᵐ z ∂μ.restrict F, Tendsto (fun n => (1 - η n z) ^ 2) atTop (𝓝 0) := by
    filter_upwards [haed] with z hzD
    have hh : (fun n => (1 - η n z) ^ 2) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
      filter_upwards [hl z hzD] with n hn
      simp [hn]
    exact tendsto_const_nhds.congr' hh.symm
  have h := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hmeas
    (integrableOn_const hF.measure_ne_top) hdom hlim
  simpa using h

omit [MeasurableSpace E] [BorelSpace E] in
/-- For a compactly supported C² function θ there is K ≥ 0 with |∂θ(v)|² ≤ K ‖v‖² at all points,
where ∂θ is the complex-linear part of the differential. -/
theorem compact_dz_bound (hθ : ContDiff ℝ 2 θ) (hc : HasCompactSupport θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z v, Complex.normSq (dzPart (fderiv ℝ θ z) v) ≤ K * ‖v‖ ^ 2 := by
  have hd : Continuous (fderiv ℝ θ) := hθ.continuous_fderiv (by norm_num)
  have hdc : HasCompactSupport (fderiv ℝ θ) := hc.fderiv ℝ
  obtain ⟨C, hC⟩ := hd.bounded_above_of_compact_support hdc
  let B : ℝ := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  have hbound (z v : E) : |fderiv ℝ θ z v| ≤ B * ‖v‖ := by
    have hh := (fderiv ℝ θ z).le_opNorm v
    have hC' : ‖fderiv ℝ θ z‖ ≤ B := (hC z).trans (le_max_left _ _)
    simpa [Real.norm_eq_abs] using hh.trans (mul_le_mul_of_nonneg_right hC' (norm_nonneg v))
  refine ⟨B ^ 2, sq_nonneg B, ?_⟩
  intro z v
  have h1 := hbound z v
  have h2 := hbound z (Complex.I • v)
  have hnorm : ‖Complex.I • v‖ = ‖v‖ := by rw [norm_smul]; simp
  rw [hnorm] at h2
  have hs1 : (fderiv ℝ θ z v) ^ 2 ≤ (B * ‖v‖) ^ 2 := by
    nlinarith [abs_nonneg (fderiv ℝ θ z v), sq_abs (fderiv ℝ θ z v)]
  have hs2 : (fderiv ℝ θ z (Complex.I • v)) ^ 2 ≤ (B * ‖v‖) ^ 2 := by
    nlinarith [abs_nonneg (fderiv ℝ θ z (Complex.I • v)), sq_abs (fderiv ℝ θ z (Complex.I • v))]
  rw [normSq_dzPart]
  nlinarith [sq_nonneg (B * ‖v‖)]

end KahlerExtension
