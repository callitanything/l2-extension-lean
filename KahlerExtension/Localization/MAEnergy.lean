module

public import KahlerExtension.Localization.LeviRank
public import KahlerExtension.Foundations.MongeAmpere.SmoothMA
public import KahlerExtension.Cutoffs.Smooth.Defs
public import KahlerExtension.Foundations.Plane.GoodSet

/-!
# First derivative bound for the mass of a cutoff

The rate in Proposition 4.1 comes from pairing the differential
of the cutoff with the differential of the bounded potential.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {D : Set E} {T : E → E →L[ℂ] E} {θ u χ : E → ℝ} {n : ℕ}

/-- Let χ be a cutoff of index n for the form T on D, let θ ≥ 0 be a C² function, and let u be
smooth, nonnegative and with nonnegative Levi form on the support of θ. Assume that the supports
of θ and u meet only in D and that χ = 1 where the supports of dθ and u meet. Then at every point
the negative of the pairing `planeEnergy` of d(θ (1 - χ)) and du for the Levi form of u is at
most 2⁻ⁿ θ times the sum of the mixed density of T with u and the mixed density of u with u². -/
theorem ma_energy_bound (hu : ContDiff ℝ ∞ u)
    (hχ : IsSmoothCutoff D T n χ) (hθ : ContDiff ℝ 2 θ)
    (hz : tsupport θ ∩ tsupport u ⊆ D)
    (hθ₀ : ∀ z, 0 ≤ θ z)
    (hub : ∀ z ∈ tsupport θ, 0 ≤ u z ∧ ∀ v, 0 ≤ leviValue u z v)
    (ho : ∀ z ∈ tsupport (fderiv ℝ θ) ∩ tsupport u, χ z = 1) (a b z : E) :
    let B := smoothLeviField u z
    let X := planeEnergy B a b (fderiv ℝ (fun x => θ x * (1 - χ x)) z) (fderiv ℝ u z)
    (-X) ≤ ((2 : ℝ) ^ n)⁻¹ * (θ z * planeLevi (T z) a b u z +
      θ z * planeLevi B a b (fun x => u x ^ 2) z) := by
  dsimp only
  let B := smoothLeviField u z
  have hB (v : E) : formValue B v = leviValue u z v := (smoothLeviField_spec hu).2.2.1 z v
  have hdθ : DifferentiableAt ℝ θ z := hθ.differentiable (by norm_num) z
  have hdχ : DifferentiableAt ℝ χ z := hχ.1.differentiable (by simp) z
  have hder : fderiv ℝ (fun x => θ x * (1 - χ x)) z =
      (1 - χ z) • fderiv ℝ θ z - θ z • fderiv ℝ χ z := by
    rw [fderiv_fun_mul hdθ (hdχ.const_sub 1), fderiv_const_sub]
    module
  by_cases ht : z ∈ tsupport θ
  · by_cases huv : z ∈ tsupport u
    · have hzD := hz ⟨ht, huv⟩
      have hdu : ∀ v, 0 ≤ leviValue u z v := (hub z ht).2
      have hp : ∀ v, 0 ≤ formValue B v := fun v => by rw [hB]; exact hdu v
      have hoz : (1 - χ z) • fderiv ℝ θ z = 0 := by
        by_cases h : z ∈ tsupport (fderiv ℝ θ)
        · rw [ho z ⟨h, huv⟩]; simp
        · rw [image_eq_zero_of_notMem_tsupport h]; simp
      have he : planeEnergy B a b (fderiv ℝ (fun x => θ x * (1 - χ x)) z)
          (fderiv ℝ u z) = -θ z * planeEnergy B a b (fderiv ℝ χ z) (fderiv ℝ u z) := by
        rw [hder, hoz]
        simp [planeEnergy, cyclicValue]
        ring
      rw [he]
      let t : ℝ := ((2 : ℝ) ^ n)⁻¹
      have htpos : 0 < t := by dsimp [t]; positivity
      have ht2 : t ^ 2 = ((4 : ℝ) ^ n)⁻¹ := by
        have he : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
          rw [pow_two, ← mul_pow]; norm_num
        change ((2 : ℝ) ^ n)⁻¹ ^ 2 = ((4 : ℝ) ^ n)⁻¹
        rw [inv_pow, he]
      have hc := planeEnergy_cauchy B a b (fderiv ℝ χ z) (fderiv ℝ u z) hp
      have h1 := planeEnergy_le_metric hdu (T z) B hB (fderiv ℝ χ z) a b (hχ.2.2.2.2 z hzD)
      have h2 := planeEnergy_le_square B hp a b (hu.contDiffAt.of_le (by norm_num)) (hub z ht).1 hdu
      have hq : 0 ≤ planeEnergy B a b (fderiv ℝ χ z) (fderiv ℝ χ z) := by
        rw [planeEnergy_self]; exact mul_nonneg (by norm_num) (hp _)
      have hr : 0 ≤ planeEnergy B a b (fderiv ℝ u z) (fderiv ℝ u z) := by
        rw [planeEnergy_self]; exact mul_nonneg (by norm_num) (hp _)
      rw [← ht2] at h1
      have hsum : planeEnergy B a b (fderiv ℝ χ z) (fderiv ℝ u z) ≤
          t * (planeLevi (T z) a b u z + planeLevi B a b (fun x => u x ^ 2) z) := by
        have hh : 0 ≤ t ^ 2 * planeLevi (T z) a b u z := le_trans hq h1
        have htL : 0 ≤ planeLevi (T z) a b u z := by nlinarith [sq_pos_of_pos htpos]
        have hsq : 0 ≤ planeLevi B a b (fun x => u x ^ 2) z := by linarith
        have hs : 0 ≤ (t * (planeLevi (T z) a b u z) -
            t * planeLevi B a b (fun x => u x ^ 2) z) ^ 2 := sq_nonneg _
        have hc' : planeEnergy B a b (fderiv ℝ χ z) (fderiv ℝ u z) ^ 2 ≤
            t ^ 2 * planeLevi (T z) a b u z * planeLevi B a b (fun x => u x ^ 2) z := by
          nlinarith [mul_nonneg (sub_nonneg.mpr h1) hr,
            mul_nonneg (mul_nonneg (sq_nonneg t) htL) (sub_nonneg.mpr h2)]
        have hsq' : planeEnergy B a b (fderiv ℝ χ z) (fderiv ℝ u z) ^ 2 ≤
            (t * (planeLevi (T z) a b u z + planeLevi B a b (fun x => u x ^ 2) z)) ^ 2 := by
          nlinarith
        have hnon : 0 ≤ t * (planeLevi (T z) a b u z + planeLevi B a b (fun x => u x ^ 2) z) := by positivity
        nlinarith
      simp only [neg_mul, neg_neg]
      change θ z * planeEnergy B a b (fderiv ℝ χ z) (fderiv ℝ u z) ≤
        t * (θ z * planeLevi (T z) a b u z + θ z * planeLevi B a b (fun x => u x ^ 2) z)
      nlinarith [mul_le_mul_of_nonneg_left hsum (hθ₀ z)]
    · have hu0 : fderiv ℝ u z = 0 := fderiv_of_notMem_tsupport ℝ huv
      have huL : planeLevi (T z) a b u z = 0 := planeLevi_vanish a b huv
      have hsupp : z ∉ tsupport (fun x => u x ^ 2) := by
        intro h; apply huv; exact (show tsupport (fun x => u x ^ 2) ⊆ tsupport u from by
          simpa only [pow_two] using (tsupport_mul_subset_left : tsupport (fun x => u x * u x) ⊆ tsupport u)) h
      have huL2 : planeLevi B a b (fun x => u x ^ 2) z = 0 := planeLevi_vanish a b hsupp
      change -planeEnergy B a b _ _ ≤ ((2 : ℝ) ^ n)⁻¹ *
        (θ z * planeLevi (T z) a b u z + θ z * planeLevi B a b (fun x => u x ^ 2) z)
      simp [hu0, huL, huL2, planeEnergy, cyclicValue]
  · have hθz : θ z = 0 := image_eq_zero_of_notMem_tsupport ht
    have hθd : fderiv ℝ θ z = 0 := fderiv_of_notMem_tsupport ℝ ht
    rw [hder, hθz, hθd]
    simp [planeEnergy, cyclicValue]

end KahlerExtension
