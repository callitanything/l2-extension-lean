module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removing the cutoff in a closedness test

The error in Lemma 6.1(b) is a product. One factor has uniformly
bounded energy and the other tends to zero. This formulation also
covers the case when the limiting test is identically zero.
-/

public section

noncomputable section

open Set MeasureTheory Filter Topology

namespace KahlerExtension

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem cutoff_integrable {g : X → ℝ} (hg : Integrable g μ)
    {e : X → ℝ} (hme : AEStronglyMeasurable e μ)
    (he : ∀ᵐ x ∂μ, e x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x => e x * g x) μ := by
  apply hg.abs.mono' (hme.mul hg.aestronglyMeasurable)
  filter_upwards [he] with x hx
  change |e x * g x| ≤ |g x|
  rw [abs_mul, abs_of_nonneg hx.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hx.2

private theorem cutoff_integral_tendsto {g : X → ℝ} (hg : Integrable g μ)
    {η : ℕ → X → ℝ} (hm : ∀ j, AEStronglyMeasurable (η j) μ)
    (hb : ∀ j, ∀ᵐ x ∂μ, η j x ∈ Icc (0 : ℝ) 1)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j => η j x) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, η j x * g x ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (fun x => |g x|)
    (fun j => (hm j).mul hg.aestronglyMeasurable) hg.abs
    (fun j => by
      filter_upwards [hb j] with x hx
      change |η j x * g x| ≤ |g x|
      rw [abs_mul, abs_of_nonneg hx.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hx.2)
    (show ∀ᵐ x ∂μ, Tendsto (fun j => η j x * g x) atTop (𝓝 ((fun _ : X => (0 : ℝ)) x)) from by
      filter_upwards [hl] with x hx
      simpa using hx.mul_const (g x))
  simpa using h

/-- An abstract limit argument. Let f and B ≥ 0 be integrable, let the functions Z_j have integral
zero, and let the functions H_j ≥ 0 have integrals bounded by one constant. If η_j takes values in
[0, 1], tends to zero almost everywhere, and satisfies (Z_j - (1 - η_j) f)² ≤ 4 η_j B H_j almost
everywhere, then f has integral zero. -/
theorem integral_zero_of_energy_error {f B : X → ℝ} {M : ℝ}
    {Z H η : ℕ → X → ℝ} (hf : Integrable f μ) (hb : Integrable B μ)
    (hb₀ : ∀ᵐ x ∂μ, 0 ≤ B x)
    (hz : ∀ j, Integrable (Z j) μ ∧ (∫ x, Z j x ∂μ) = 0)
    (hH : ∀ j, Integrable (H j) μ ∧ (∫ x, H j x ∂μ) ≤ M)
    (hη : ∀ j, AEStronglyMeasurable (η j) μ)
    (hlt : ∀ᵐ x ∂μ, Tendsto (fun j => η j x) atTop (𝓝 0))
    (he : ∀ j, ∀ᵐ x ∂μ, η j x ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ H j x ∧
      (Z j x - (1 - η j x) * f x) ^ 2 ≤ 4 * η j x * B x * H j x) :
    (∫ x, f x ∂μ) = 0 := by
  have hcut (j : ℕ) : ∀ᵐ x ∂μ, η j x ∈ Icc (0 : ℝ) 1 :=
    (he j).mono fun _ h => h.1
  have hmain (ε : ℝ) (hε : 0 < ε) : |∫ x, f x ∂μ| ≤ ε * M := by
    let g : X → ℝ := fun x => |f x| + ε⁻¹ * B x
    have hg : Integrable g μ := hf.abs.add (hb.const_mul ε⁻¹)
    have hlim := cutoff_integral_tendsto hg hη hcut hlt
    have hlim' : Tendsto (fun j => ε * M + ∫ x, η j x * g x ∂μ)
        atTop (𝓝 (ε * M)) := by simpa using tendsto_const_nhds.add hlim
    apply ge_of_tendsto hlim'
    apply Filter.Eventually.of_forall
    intro j
    have hηg : Integrable (fun x => η j x * g x) μ :=
      cutoff_integrable hg (hη j) (hcut j)
    have hbound : ∀ᵐ x ∂μ, |f x - Z j x| ≤ ε * H j x + η j x * g x := by
      filter_upwards [he j, hb₀] with x hx hB
      have hη0 := hx.1.1
      have hH0 := hx.2.1
      have hηB : 0 ≤ η j x * B x := mul_nonneg hη0 hB
      have heq : ε * ε⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hε)
      have hpos : 0 ≤ ε * H j x + ε⁻¹ * (η j x * B x) := by positivity
      have hsq : |Z j x - (1 - η j x) * f x| ≤
          ε * H j x + ε⁻¹ * (η j x * B x) := by
        have hh := hx.2.2
        have hs := sq_nonneg (ε * H j x - ε⁻¹ * (η j x * B x))
        have ha := sq_abs (Z j x - (1 - η j x) * f x)
        nlinarith
      have htri := abs_sub (Z j x - (1 - η j x) * f x) (η j x * f x)
      rw [abs_mul, abs_of_nonneg hη0] at htri
      have heqabs : |f x - Z j x| =
          |(Z j x - (1 - η j x) * f x) - η j x * f x| := by
        calc
          |f x - Z j x| = |-(f x - Z j x)| := (abs_neg _).symm
          _ = |(Z j x - (1 - η j x) * f x) - η j x * f x| := by congr 1; ring
      rw [heqabs]
      dsimp [g]
      nlinarith
    have hi := integral_mono_ae (hf.sub (hz j).1).abs
      (((hH j).1.const_mul ε).add hηg) hbound
    change (∫ x, |f x - Z j x| ∂μ) ≤ ∫ x, ε * H j x + η j x * g x ∂μ at hi
    rw [integral_add ((hH j).1.const_mul ε) hηg, integral_const_mul] at hi
    have hnorm : |∫ x, f x ∂μ| ≤ ∫ x, |f x - Z j x| ∂μ := by
      have hh := abs_integral_le_integral_abs (f := fun x => f x - Z j x) (μ := μ)
      rw [integral_sub hf (hz j).1, (hz j).2, sub_zero] at hh
      exact hh
    nlinarith [(hH j).2]
  have hzero : |∫ x, f x ∂μ| ≤ 0 := by
    apply ge_of_tendsto (show Tendsto (fun r : ℝ => r⁻¹ * M) atTop (𝓝 0) from by
      simpa using tendsto_inv_atTop_zero.mul_const M)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact hmain r⁻¹ (inv_pos.mpr hr)
  exact abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _))

end KahlerExtension
