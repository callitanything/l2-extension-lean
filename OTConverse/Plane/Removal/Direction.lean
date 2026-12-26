module

public import KahlerExtension.Foundations.Weak.Bar

/-! # The planar conjugate differential in arbitrary directions -/

public section
noncomputable section

open Complex Set Filter Topology
open KahlerExtension

namespace OTConverse

/-- In the complex plane the conjugate differential is conjugate linear in its direction. -/
theorem barD_plane_direction (f : ℂ → ℂ) (z v : ℂ) :
    barD f z v = starRingEnd ℂ v * barD f z 1 := by
  let L := fderiv ℝ f z
  have hv : v = (v.re : ℝ) • (1 : ℂ) + v.im • Complex.I := by
    simp
  have hiv : Complex.I • v = (-v.im : ℝ) • (1 : ℂ) + v.re • Complex.I := by
    apply Complex.ext
    · simp [smul_eq_mul, Complex.mul_re]
    · simp [smul_eq_mul, Complex.mul_im]
  have hLv : L v = (v.re : ℂ) * L 1 + (v.im : ℂ) * L Complex.I := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    simp only [Complex.real_smul]
  have hLiv : L (Complex.I • v) = (-v.im : ℝ) * L 1 + (v.re : ℂ) * L Complex.I := by
    conv_lhs => rw [hiv]
    rw [map_add, map_smul, map_smul]
    simp only [Complex.real_smul]
  change L v + Complex.I * L (Complex.I • v) =
    starRingEnd ℂ v * (L 1 + Complex.I * L (Complex.I • (1 : ℂ)))
  calc
    _ = ((v.re : ℝ) : ℂ) * L 1 + (v.im : ℂ) * L Complex.I +
        Complex.I * ((-v.im : ℝ) * L 1 + (v.re : ℂ) * L Complex.I) := by
      rw [hLv, hLiv]
    _ = starRingEnd ℂ v * (L 1 + Complex.I * L (Complex.I • (1 : ℂ))) := by
      apply Complex.ext <;> simp [smul_eq_mul, Complex.mul_re, Complex.mul_im] <;> ring

end OTConverse
