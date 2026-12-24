module

public import KahlerExtension.Foundations.Levi.LocalLevi

/-!
# Elementary operations on the Levi form

Local addition, scaling and one-variable restriction for Lemma 5.6.
No differentiability outside a neighborhood of the point is needed.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {u v : E → ℝ} {p : E}

/-- The Levi form of a constant function is zero. -/
theorem leviValue_const (c : ℝ) (x w : E) :
    leviValue (fun _ => c) x w = 0 := by
  simp [leviValue, secondReal]

/-- The Levi form of a sum is the sum of the Levi forms, at a point where both functions are twice
continuously differentiable. -/
theorem leviValue_add (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) (w : E) :
    leviValue (fun z => u z + v z) p w = leviValue u p w + leviValue v p w := by
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdv : DifferentiableAt ℝ (fderiv ℝ v) p :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : fderiv ℝ (fun z => u z + v z) =ᶠ[𝓝 p] (fun z => fderiv ℝ u z + fderiv ℝ v z) := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with z hz hz'
    exact fderiv_add (hz.differentiableAt (by norm_num)) (hz'.differentiableAt (by norm_num))
  have hh : fderiv ℝ (fderiv ℝ (fun z => u z + v z)) p =
      fderiv ℝ (fderiv ℝ u) p + fderiv ℝ (fderiv ℝ v) p := by
    rw [he.fderiv_eq]
    change fderiv ℝ (fderiv ℝ u + fderiv ℝ v) p = _
    exact fderiv_add hdu hdv
  simp only [leviValue, secondReal, hh, add_apply]
  ring

/-- The Levi form of a real multiple `c` u is `c` times the Levi form of u, at a point where u is
twice continuously differentiable. -/
theorem leviValue_const_mul (c : ℝ) (hu : ContDiffAt ℝ 2 u p) (w : E) :
    leviValue (fun z => c * u z) p w = c * leviValue u p w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : fderiv ℝ (fun z => c * u z) =ᶠ[𝓝 p] (fun z => c • fderiv ℝ u z) := by
    filter_upwards [hu.eventually (by simp)] with z hz
    simpa [smul_eq_mul] using fderiv_const_mul (hz.differentiableAt (by norm_num)) c
  have hh : fderiv ℝ (fderiv ℝ (fun z => c * u z)) p =
      c • fderiv ℝ (fderiv ℝ u) p := by
    rw [he.fderiv_eq]
    change fderiv ℝ (c • fderiv ℝ u) p = _
    exact fderiv_const_smul hd c
  simp only [leviValue, secondReal, hh, smul_apply, smul_eq_mul]
  ring

/-- The Levi form of u at `p` in the direction `w` is the Levi form at 0 in the direction 1 of the
function z ↦ u(p + zw) of one complex variable. -/
theorem leviValue_line (hu : ContDiffAt ℝ 2 u p) (w : E) :
    leviValue (fun z : ℂ => u (p + z • w)) 0 1 = leviValue u p w := by
  let L : ℂ →L[ℂ] E := ContinuousLinearMap.toSpanSingleton ℂ w
  have h := leviValue_affine p L 0 1 (by simpa [L] using hu)
  simpa [L] using h

end KahlerExtension
