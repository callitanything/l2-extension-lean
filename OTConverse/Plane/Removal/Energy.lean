module

public import KahlerExtension.Foundations.Averages.ScalarParts
public import KahlerExtension.Foundations.AffineSection.Volume
public import KahlerExtension.Foundations.Potentials.Pluriharmonic
public import KahlerExtension.Foundations.Plane.Square

/-!
# Local Dirichlet estimates for smooth subharmonic functions

The Levi form of the square controls the gradient term. Moving derivatives to a compactly
supported test function makes it possible to pass to the limit without pointwise convergence
of the gradients.
-/

public section
noncomputable section

open Complex Set MeasureTheory Filter Topology
open scoped ContDiff
open KahlerExtension

namespace OTConverse

/-- A compactly supported continuous weight makes the Dirichlet energy
density of a continuously differentiable planar function integrable. -/
theorem integrable_weighted_energy {f η : ℂ → ℝ} {k : WithTop ℕ∞}
    (hf : ContDiff ℝ k f) (hk : k ≠ 0) (hη : Continuous η) (hc : HasCompactSupport η) :
    Integrable (fun z => η z * ((fderiv ℝ f z (1 : ℂ)) ^ 2 +
      (fderiv ℝ f z (Complex.I • (1 : ℂ))) ^ 2)) (complexVolume ℂ) := by
  have hfd (v : ℂ) : Continuous (fun z => fderiv ℝ f z v) :=
    (hf.continuous_fderiv hk).clm_apply continuous_const
  exact (hη.mul (((hfd 1).pow 2).add ((hfd (Complex.I • (1 : ℂ))).pow 2)))
    |>.integrable_of_hasCompactSupport hc.mul_right

/-- A nonnegative subharmonic function controls its directional energy by the Levi form of its
square, after multiplication by a nonnegative compactly supported test. -/
theorem energy_le_levi_integral {w η : ℂ → ℝ} (hw : ContDiff ℝ 2 w)
    (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η) (hη0 : ∀ z, 0 ≤ η z)
    (hw0 : ∀ z ∈ tsupport η, 0 ≤ w z)
    (hl : ∀ z ∈ tsupport η, 0 ≤ leviValue w z (1 : ℂ)) :
    (∫ z, η z * ((fderiv ℝ w z (1 : ℂ)) ^ 2 +
      (fderiv ℝ w z (Complex.I • (1 : ℂ))) ^ 2) ∂complexVolume ℂ) ≤
      2 * ∫ z, η z * leviValue (fun x => w x ^ 2) z (1 : ℂ) ∂complexVolume ℂ := by
  let A : ℂ → ℝ := fun z => η z * ((fderiv ℝ w z (1 : ℂ)) ^ 2 +
      (fderiv ℝ w z (Complex.I • (1 : ℂ))) ^ 2)
  let B : ℂ → ℝ := fun z => 2 * (η z * leviValue (fun x => w x ^ 2) z (1 : ℂ))
  have hA : Integrable A (complexVolume ℂ) :=
    integrable_weighted_energy hw (by norm_num) hη.continuous hc
  have hB : Integrable B (complexVolume ℂ) := by
    have hcont := continuous_leviValue (hw.pow 2) (1 : ℂ)
    exact ((hη.continuous.mul hcont).integrable_of_hasCompactSupport hc.mul_right).const_mul 2
  have hpoint (z : ℂ) : A z ≤ B z := by
    by_cases hz : z ∈ tsupport η
    · have hs := leviValue_square (z := z) hw.contDiffAt (1 : ℂ)
      have hn : 0 ≤ 2 * w z * leviValue w z (1 : ℂ) :=
        mul_nonneg (mul_nonneg (by norm_num) (hw0 z hz)) (hl z hz)
      have hprod := mul_nonneg (hη0 z) hn
      dsimp [A, B]
      rw [hs]
      simp only [smul_eq_mul, mul_one] at *
      nlinarith
    · simp [A, B, image_eq_zero_of_notMem_tsupport hz]
  have hi := integral_mono hA hB hpoint
  simpa [A, B, integral_const_mul] using hi

/-- A uniformly bounded sequence of nonnegative subharmonic functions converging almost everywhere
 to a constant has vanishing local directional Dirichlet energy. -/
theorem energy_tendsto_zero {w : ℕ → ℂ → ℝ} {η : ℂ → ℝ}
    (hw : ∀ n, ContDiff ℝ 2 (w n)) (hη : ContDiff ℝ 2 η)
    (hc : HasCompactSupport η) (hη0 : ∀ z, 0 ≤ η z)
    (hb : ∀ n z, z ∈ tsupport η → w n z ∈ Icc (0 : ℝ) 3)
    (hl : ∀ n z, z ∈ tsupport η → 0 ≤ leviValue (w n) z (1 : ℂ))
    (hlim : ∀ᵐ z ∂complexVolume ℂ, z ∈ tsupport η →
      Tendsto (fun n => w n z) atTop (𝓝 3)) :
    Tendsto (fun n => ∫ z, η z * ((fderiv ℝ (w n) z (1 : ℂ)) ^ 2 +
      (fderiv ℝ (w n) z (Complex.I • (1 : ℂ))) ^ 2) ∂complexVolume ℂ) atTop (𝓝 0) := by
  let t : ℂ → ℝ := fun z => leviValue η z (1 : ℂ)
  have ht : Continuous t := continuous_leviValue hη (1 : ℂ)
  have htc : HasCompactSupport t := hasCompactSupport_leviValue hc (1 : ℂ)
  have htzero (z : ℂ) (hz : z ∉ tsupport η) : t z = 0 := by
    have hd : z ∉ tsupport (fderiv ℝ η) := fun hh => hz ((tsupport_fderiv_subset ℝ) hh)
    have he := fderiv_of_notMem_tsupport ℝ hd
    simp [t, leviValue, secondReal, he]
  have hstrong (n : ℕ) : AEStronglyMeasurable (fun z => w n z ^ 2 * t z) (complexVolume ℂ) :=
    (((hw n).continuous.pow 2).mul ht).aestronglyMeasurable
  have hbound : Integrable (fun z => (9 : ℝ) * |t z|) (complexVolume ℂ) :=
    (ht.abs.integrable_of_hasCompactSupport htc.abs).const_mul 9
  have hdom (n : ℕ) : ∀ᵐ z ∂complexVolume ℂ, ‖w n z ^ 2 * t z‖ ≤ 9 * |t z| := by
    filter_upwards with z
    by_cases hz : z ∈ tsupport η
    · have hh := hb n z hz
      have hs : w n z ^ 2 ≤ 9 := by nlinarith [hh.1, hh.2, sq_nonneg (w n z - 3)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    · simp [htzero z hz]
  have hpoint : ∀ᵐ z ∂complexVolume ℂ,
      Tendsto (fun n => w n z ^ 2 * t z) atTop (𝓝 (9 * t z)) := by
    filter_upwards [hlim] with z hz
    by_cases hzs : z ∈ tsupport η
    · simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num] using ((hz hzs).pow 2).mul_const (t z)
    · simp [htzero z hzs]
  have hconv := tendsto_integral_of_dominated_convergence (fun z => (9 : ℝ) * |t z|)
    hstrong hbound hdom hpoint
  have htint : (∫ z, t z ∂complexVolume ℂ) = 0 := by
    have hi := integral_levi_parts (μ := complexVolume ℂ)
      (f := fun _ : ℂ => (1 : ℝ)) (g := η) contDiff_const hη hc (1 : ℂ)
    simpa [t, leviValue_const] using hi.symm
  have hlimint : Tendsto (fun n => ∫ z, w n z ^ 2 * t z ∂complexVolume ℂ) atTop (𝓝 0) := by
    simpa [integral_const_mul, htint] using hconv
  have hupper : Tendsto (fun n => 2 * ∫ z, η z * leviValue (fun x => w n x ^ 2) z (1 : ℂ)
      ∂complexVolume ℂ) atTop (𝓝 0) := by
    have heq (n : ℕ) : (∫ z, η z * leviValue (fun x => w n x ^ 2) z (1 : ℂ) ∂complexVolume ℂ) =
        ∫ z, w n z ^ 2 * t z ∂complexVolume ℂ :=
      integral_levi_parts (μ := complexVolume ℂ) ((hw n).pow 2) hη hc (1 : ℂ)
    simpa only [heq, mul_zero] using hlimint.const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
  · intro n
    apply integral_nonneg
    intro z
    exact mul_nonneg (hη0 z) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · intro n
    exact energy_le_levi_integral (hw n) hη hc hη0 (fun z hz => (hb n z hz).1) (hl n)

end OTConverse
