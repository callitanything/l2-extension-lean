module

public import KahlerExtension.Foundations.MongeAmpere.SmoothCapacity

/-!
# A pointwise inequality for a bounded potential

For the planar form of Lemma 3.3, integrate this inequality
using the Stokes formula tested on the two squares.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f u : E → ℝ}

/-- The pointwise inequality behind `plane_caccioppoli`. If 0 ≤ u(z) ≤ 1, u has nonnegative Levi
form at z, and A is nonnegative, then 2 f² `planeLevi A a b u` is at most 16 times the energy
density of f plus the two terms that arise from integration by parts of f² against (u + 1)². -/
theorem local_energy_point (A : E →L[ℂ] E) (hp : ∀ v, 0 ≤ formValue A v)
    (a b z : E) (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ ∞ u)
    (hb : u z ∈ Icc (0 : ℝ) 1) (hl : ∀ v, 0 ≤ leviValue u z v) :
    let g := fun y => (u y + 1) ^ 2
    2 * (f z ^ 2 * planeLevi A a b u z) ≤
      16 * planeEnergy A a b (fderiv ℝ f z) (fderiv ℝ f z) +
      (planeEnergy A a b (fderiv ℝ (fun x => f x ^ 2) z) (fderiv ℝ g z) +
        f z ^ 2 * planeLevi A a b g z) := by
  dsimp only
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  have hdu : Differentiable ℝ u := hu2.differentiable (by norm_num)
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hder (y : E) : fderiv ℝ (fun x => u x + 1) y = fderiv ℝ u y := by
    rw [fderiv_fun_add (hdu y) (differentiableAt_const (1 : ℝ))]
    simp
  have hlevi : planeLevi A a b (fun x => u x + 1) z = planeLevi A a b u z := by
    have heq : (fderiv ℝ (fun x => u x + 1)) = fderiv ℝ u := funext hder
    simp only [planeLevi, heq]
  have hsquare := planeLevi_square A a b ((hu2.add contDiff_const).contDiffAt :
    ContDiffAt ℝ 2 (fun x => u x + 1) z)
  rw [hlevi, hder] at hsquare
  have hfder : fderiv ℝ (fun x => f x ^ 2) z = (2 * f z) • fderiv ℝ f z := by
    rw [fderiv_fun_pow 2 (hdf z)]
    simp [nsmul_eq_mul]
  have hgder : fderiv ℝ (fun x => (u x + 1) ^ 2) z =
      (2 * (u z + 1)) • fderiv ℝ u z := by
    have hwd : DifferentiableAt ℝ (fun x => u x + 1) z := by fun_prop
    rw [fderiv_fun_pow 2 hwd, hder]
    simp [nsmul_eq_mul, mul_add]
  have hcross : planeEnergy A a b (fderiv ℝ (fun x => f x ^ 2) z)
      (fderiv ℝ (fun x => (u x + 1) ^ 2) z) =
      4 * f z * (u z + 1) * planeEnergy A a b (fderiv ℝ f z) (fderiv ℝ u z) := by
    rw [hfder, hgder]
    simp [planeEnergy, cyclicValue]
    ring
  have hnon : 0 ≤ planeLevi A a b u z := by
    apply planeHessian_nonneg A a b _ hp
    intro v
    have hh := hl v
    change 0 ≤ ((fderiv ℝ (fderiv ℝ u) z v v) +
      (fderiv ℝ (fderiv ℝ u) z (Complex.I • v) (Complex.I • v))) / 4 at hh
    linarith
  have hedu : 0 ≤ planeEnergy A a b (fderiv ℝ u z) (fderiv ℝ u z) := by
    rw [planeEnergy_self]
    exact mul_nonneg (by norm_num) (hp _)
  have hepos : 0 ≤ planeEnergy A a b
      (4 • fderiv ℝ f z + ((f z * (u z + 1)) / 2) • fderiv ℝ u z)
      (4 • fderiv ℝ f z + ((f z * (u z + 1)) / 2) • fderiv ℝ u z) := by
    rw [planeEnergy_self]
    exact mul_nonneg (by norm_num) (hp _)
  have heeq : planeEnergy A a b
      (4 • fderiv ℝ f z + ((f z * (u z + 1)) / 2) • fderiv ℝ u z)
      (4 • fderiv ℝ f z + ((f z * (u z + 1)) / 2) • fderiv ℝ u z) =
      16 * planeEnergy A a b (fderiv ℝ f z) (fderiv ℝ f z) +
      4 * f z * (u z + 1) * planeEnergy A a b (fderiv ℝ f z) (fderiv ℝ u z) +
      ((f z * (u z + 1)) / 2) ^ 2 * planeEnergy A a b (fderiv ℝ u z) (fderiv ℝ u z) := by
    have hc := planeEnergy_comm A a b (fderiv ℝ f z) (fderiv ℝ u z)
    simp [planeEnergy, cyclicValue] at hc ⊢
    linear_combination -(2 * f z * (u z + 1)) * hc
  rw [heeq] at hepos
  have hw : 0 ≤ 1 - (u z + 1) ^ 2 / 4 := by nlinarith [hb.1, hb.2]
  have heextra := mul_nonneg (mul_nonneg (sq_nonneg (f z)) hw) hedu
  have hlextra := mul_nonneg (mul_nonneg (sq_nonneg (f z)) hb.1) hnon
  rw [hcross, hsquare]
  nlinarith

end KahlerExtension
