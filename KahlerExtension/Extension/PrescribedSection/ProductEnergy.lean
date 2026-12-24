module

public import KahlerExtension.Localization.LeviRank
public import KahlerExtension.Foundations.MongeAmpere.SmoothCapacity
public import KahlerExtension.Cutoffs.Smooth.Defs

/-!
# Energy of a metric cutoff times a fixed test

In the planar case of Lemma 3.3, the energy density of the product is
bounded by two terms. One is small against the metric. The other is a Euclidean mixed density
weighted by the square of the error in the cutoff.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {θ : E → ℝ} {c K : ℝ} {u χ : E → ℝ}

/-- A pointwise bound for the energy density of θ (1 - χ) with respect to the Levi form of u at z.
Let u be smooth with nonnegative Levi form at z. If the squared complex derivatives of χ and θ are
at most c `formValue A` and K |·|², and 0 ≤ θ(z) ≤ 1, then the density is at most
2 c `planeLevi A a b u` plus 2 K (1 - χ)² times the Euclidean mixed density of u. -/
theorem cutoff_product_energy (A : E →L[ℂ] E) (a b z : E) (hu : ContDiff ℝ ∞ u)
    (hl : ∀ v, 0 ≤ leviValue u z v)
    (hθ : ContDiff ℝ 2 θ) (hc : DifferentiableAt ℝ χ z)
    (hθb : θ z ∈ Icc (0 : ℝ) 1)
    (hd : ∀ v, Complex.normSq (dzPart (fderiv ℝ χ z) v) ≤ c * formValue A v)
    (hK : ∀ v, Complex.normSq (dzPart (fderiv ℝ θ z) v) ≤ K * ‖v‖ ^ 2) :
    let f := fun y => θ y * (1 - χ y)
    planeEnergy (smoothLeviField u z) a b (fderiv ℝ f z) (fderiv ℝ f z) ≤
      2 * (c * planeLevi A a b u z) +
        2 * K * ((1 - χ z) ^ 2 * planeLevi (ContinuousLinearMap.id ℂ E) a b u z) := by
  let T := smoothLeviField u z
  let l := fderiv ℝ θ z
  let m := fderiv ℝ χ z
  let X : E →L[ℝ] ℝ := (1 - χ z) • l
  let Y : E →L[ℝ] ℝ := θ z • m
  have hspec : ∀ v, formValue T v = leviValue u z v := (smoothLeviField_spec hu).2.2.1 z
  have hp : ∀ v, 0 ≤ formValue T v := fun v => (hspec v).symm ▸ hl v
  have hθd := (hθ.differentiable (by norm_num) z)
  have heder : fderiv ℝ (fun y => θ y * (1 - χ y)) z = X - Y := by
    change fderiv ℝ (θ * ((fun _ => (1 : ℝ)) - χ)) z = X - Y
    rw [fderiv_mul hθd ((differentiableAt_const (c := (1 : ℝ))).sub hc), fderiv_sub (differentiableAt_const (1 : ℝ)) hc]
    ext v
    simp [X, Y, l, m, smul_eq_mul]
    ring
  have hmetric := planeEnergy_le_metric hl A T hspec m a b hd
  have hid : ∀ v, Complex.normSq (dzPart l v) ≤ K * formValue (ContinuousLinearMap.id ℂ E) v := by
    intro v
    simpa [l, formValue, Complex.sq_norm, ← Complex.ofReal_pow] using hK v
  have heuclid := planeEnergy_le_metric hl (ContinuousLinearMap.id ℂ E) T hspec l a b hid
  have hnon (k : E →L[ℝ] ℝ) : 0 ≤ planeEnergy T a b k k := by
    rw [planeEnergy_self]
    exact mul_nonneg (by norm_num) (hp _)
  have hplus := hnon (X + Y)
  have hcalc : planeEnergy T a b (X - Y) (X - Y) + planeEnergy T a b (X + Y) (X + Y) =
      2 * planeEnergy T a b X X + 2 * planeEnergy T a b Y Y := by
    simp [planeEnergy, cyclicValue]
    ring
  have hX : planeEnergy T a b X X = (1 - χ z) ^ 2 * planeEnergy T a b l l := by
    simp [X, planeEnergy, cyclicValue]
    ring
  have hY : planeEnergy T a b Y Y = θ z ^ 2 * planeEnergy T a b m m := by
    simp [Y, planeEnergy, cyclicValue]
    ring
  have ht : θ z ^ 2 ≤ 1 := by nlinarith [hθb.1, hθb.2]
  have hm0 := hnon m
  have hmul := mul_le_mul_of_nonneg_left heuclid (sq_nonneg (1 - χ z))
  have hθmul := mul_le_mul_of_nonneg_right ht hm0
  change planeEnergy T a b (fderiv ℝ (fun y => θ y * (1 - χ y)) z) _ ≤ _
  rw [heder]
  rw [hX, hY] at hcalc
  nlinarith

end KahlerExtension
