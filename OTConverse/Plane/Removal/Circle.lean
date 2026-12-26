module

public import OTConverse.Plane.Removal.Angular
public import OTConverse.Plane.Removal.PolarIntegral
public import OTConverse.Plane.Removal.CutoffLimit
public import KahlerExtension.Foundations.MongeAmpere.RadialCut
public import KahlerExtension.Foundations.Pluripolar.PolarCover

/-!
# Circles avoiding compact polar sets

If every small circle met the polar set, integration over an annulus would give a positive
lower bound independent of the cutoff. The cutoffs have vanishing deficit and variation,
ruling out this possibility.
-/

public section
noncomputable section

open Complex Metric Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
open KahlerExtension

namespace OTConverse

/-- Every compact polar set admits arbitrarily small avoiding circles centered at zero. -/
theorem polar_avoiding_circle_zero {K : Set ℂ} (hK : IsCompact K) (hp : IsPluripolar K)
    {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ Disjoint (sphere (0 : ℂ) r) K := by
  by_contra hn
  have hinter (r : ℝ) (hr : 0 < r) (hrR : r < R) : ¬Disjoint (sphere (0 : ℂ) r) K := by
    intro hdis
    exact hn ⟨r, hr, hrR, hdis⟩
  let a : ℝ := R / 4
  let b : ℝ := R / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hbR : b < R := by dsimp [b]; linarith
  let S : Set ℂ := closedBall 0 (2 * R)
  let K' : Set ℂ := K ∩ closedBall 0 R
  have hSc : IsCompact S := isCompact_closedBall _ _
  have hKc : IsCompact K' := hK.inter_right isClosed_closedBall
  have hKS : K' ⊆ S := by
    intro z hz
    exact closedBall_subset_closedBall (by linarith : R ≤ 2 * R) hz.2
  have hKp : IsPluripolar K' := hp.mono inter_subset_left
  obtain ⟨θ, hθ, hθc, hθs, hθb, hθone, _⟩ := radial_cutoff (0 : ℂ) hR (by linarith : R < 2 * R)
  have hθS : tsupport θ ⊆ S := hθs.trans ball_subset_closedBall
  have hθ0 (z : ℂ) : 0 ≤ θ z := (hθb z).1
  obtain ⟨φ, hφ, hφb, hφK, hφlim, hφen⟩ := polar_small_energy_cutoffs hKc hSc hKS hKp
    (hθ.of_le (by simp)) hθc hθ0 hθS
  let C : ℝ := 2 * Real.pi * b
  let F : ℕ → ℂ → ℝ := fun n z => θ z * ((1 - φ n z) + C *
    (|fderiv ℝ (φ n) z (1 : ℂ)| + |fderiv ℝ (φ n) z (Complex.I • (1 : ℂ))|))
  have hFcont (n : ℕ) : Continuous (F n) := by
    have hfd (v : ℂ) : Continuous (fun z => fderiv ℝ (φ n) z v) :=
      ((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const
    exact hθ.continuous.mul ((continuous_const.sub (hφ n).continuous).add
      (continuous_const.mul ((hfd 1).abs.add ((hfd (Complex.I • (1 : ℂ))).abs))))
  have hFc (n : ℕ) : HasCompactSupport (F n) := hθc.mul_right
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hF0 (n : ℕ) (z : ℂ) : 0 ≤ F n z := by
    apply mul_nonneg (hθ0 z)
    exact add_nonneg (sub_nonneg.mpr (hφb n z).2)
      (mul_nonneg hC0 (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hFlim : Tendsto (fun n => ∫ z, F n z ∂complexVolume ℂ) atTop (𝓝 0) := by
    apply cutoff_deficit_variation_tendsto_zero (fun n => (hφ n).of_le (by simp)) hφb
      hθ.continuous hθc hθ0 _ hφen C
    filter_upwards [hφlim] with z hz hzθ
    exact hz (hθS hzθ)
  have hcir (n : ℕ) (r : ℝ) (hr : r ∈ Ioc a b) :
      2 * Real.pi ≤ ∫ t in (-Real.pi)..Real.pi, F n (circleMap 0 r t) := by
    have hr0 : 0 < r := ha.trans hr.1
    have hrR : r < R := lt_of_le_of_lt hr.2 hbR
    obtain ⟨t, ht, htK⟩ := sphere_has_angle hr0 (hinter r hr0 hrR)
    have htK' : circleMap 0 r t ∈ K' := by
      refine ⟨htK, ?_⟩
      have hs := circleMap_mem_sphere (0 : ℂ) hr0.le t
      exact closedBall_subset_closedBall hrR.le (sphere_subset_closedBall hs)
    have htzero : φ n (circleMap 0 r t) = 0 :=
      image_eq_zero_of_notMem_tsupport (hφK n _ htK')
    have h := circle_deficit_or_variation ((hφ n).of_le (by simp)) hr0 hr.2 ⟨t, ht, htzero⟩
    have hθcirc (t : ℝ) : θ (circleMap 0 r t) = 1 := by
      apply hθone
      have hs := circleMap_mem_sphere (0 : ℂ) hr0.le t
      exact closedBall_subset_closedBall hrR.le (sphere_subset_closedBall hs)
    have hfd (v : ℂ) : Continuous (fun z => fderiv ℝ (φ n) z v) :=
      ((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const
    have hi1 : IntervalIntegrable (fun t => 1 - φ n (circleMap 0 r t)) volume (-Real.pi) Real.pi :=
      (continuous_const.sub ((hφ n).continuous.comp (continuous_circleMap 0 r))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => |fderiv ℝ (φ n) (circleMap 0 r t) (1 : ℂ)| +
        |fderiv ℝ (φ n) (circleMap 0 r t) (Complex.I • (1 : ℂ))|) volume (-Real.pi) Real.pi :=
      (((hfd 1).comp (continuous_circleMap 0 r)).abs.add
        (((hfd (Complex.I • (1 : ℂ))).comp (continuous_circleMap 0 r)).abs)).intervalIntegrable _ _
    have heq : (∫ t in (-Real.pi)..Real.pi, F n (circleMap 0 r t)) =
        (∫ t in (-Real.pi)..Real.pi, 1 - φ n (circleMap 0 r t)) + C *
          ∫ t in (-Real.pi)..Real.pi, (|fderiv ℝ (φ n) (circleMap 0 r t) (1 : ℂ)| +
            |fderiv ℝ (φ n) (circleMap 0 r t) (Complex.I • (1 : ℂ))|) := by
      simp only [F, hθcirc, one_mul, intervalIntegral.integral_add hi1 (hi2.const_mul C),
        intervalIntegral.integral_const_mul]
    rw [heq]
    simpa [C] using h
  have hbound (n : ℕ) : (b - a) * (a * (2 * Real.pi)) ≤ ∫ z, F n z ∂complexVolume ℂ :=
    polar_integral_lower_bound (hFcont n) (hFc n) (hF0 n) ha hab (by positivity) (hcir n)
  have hba : 0 < b - a := by dsimp [a, b]; linarith
  have hcpos : 0 < (b - a) * (a * (2 * Real.pi)) := by positivity
  have hcontr := ge_of_tendsto hFlim (Filter.Eventually.of_forall hbound)
  linarith

/-- Every compact polar set admits arbitrarily small avoiding circles around any given center. -/
theorem polar_avoiding_circle {K : Set ℂ} (hK : IsCompact K) (hp : IsPluripolar K)
    (p : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ Disjoint (sphere p r) K := by
  let K₀ : Set ℂ := (fun z : ℂ => z + p) ⁻¹' K
  have hK₀c : IsCompact K₀ := by
    have he : K₀ = (fun z : ℂ => z - p) '' K := by
      ext z
      simp only [K₀, mem_preimage, mem_image]
      constructor
      · intro hz
        exact ⟨z + p, hz, by simp⟩
      · rintro ⟨w, hw, rfl⟩
        simpa using hw
    rw [he]
    exact hK.image (continuous_id.sub continuous_const)
  have hK₀p : IsPluripolar K₀ := by
    simpa [K₀, sub_eq_add_neg] using hp.translate_preimage (-p)
  obtain ⟨r, hr, hrR, hd⟩ := polar_avoiding_circle_zero hK₀c hK₀p hR
  refine ⟨r, hr, hrR, disjoint_left.mpr ?_⟩
  intro z hzs hzK
  have hz0 : z - p ∈ sphere (0 : ℂ) r := by
    simpa [mem_sphere, dist_zero_right, Complex.dist_eq] using hzs
  have hzK₀ : z - p ∈ K₀ := by simpa [K₀] using hzK
  exact (disjoint_left.mp hd) hz0 hzK₀

end OTConverse
