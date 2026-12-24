module

public import KahlerExtension.Foundations.Levi.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# A second order estimate uniform near one center

The weak sign in Lemma 3.4(b) will be tested on smooth averages.
Keep the Hessian fixed while the center varies.
-/

public section

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {f : ℂ → ℝ}

/-- A Taylor bound that is uniform in the center. For f twice continuously differentiable on ℂ, for
all `y` near `x` and all small `h`, the value f(y + h) differs from f(y) + Df(y) h plus half the
second derivative at the fixed point `x` in the direction `h` by at most ε ‖h‖². -/
theorem taylor_near (hf : ContDiff ℝ 2 f) (x : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ ball x δ, ∀ h : ℂ, ‖h‖ < δ →
      |f (y + h) - f y - fderiv ℝ f y h - secondReal f x h / 2| ≤ ε * ‖h‖ ^ 2 := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hstrict := hd.hasStrictFDerivAt (x := x) (by norm_num)
  have hsmall := hstrict.isLittleO.bound hε
  obtain ⟨d, hdpos, hdsub⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨d / 3, by positivity, ?_⟩
  intro y hy h hh
  have hy' : dist y x < d / 3 := hy
  let H := fderiv ℝ (fderiv ℝ f) x
  let g : ℝ → ℝ := fun t => f (y + t • h) - f y - t * fderiv ℝ f y h - t ^ 2 / 2 * H h h
  let g' : ℝ → ℝ := fun t => fderiv ℝ f (y + t • h) h - fderiv ℝ f y h - t * H h h
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖t • h‖ ≤ ‖h‖ := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg h) ht.2
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t := by
    intro t ht
    have hf' : DifferentiableAt ℝ f (y + t • h) := (hf.differentiable (by norm_num)) _
    dsimp [g, g']
    have hder := (((hf'.hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id' t).smul_const h).const_add y)).sub_const (f y)).sub
      ((hasDerivAt_id' t).mul_const (fderiv ℝ f y h))).sub
      ((((hasDerivAt_id' t).pow 2).div_const 2).mul_const (H h h))
    simp only [one_smul, one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hder
    have hnum : (fderiv ℝ f (y + t • h)) h - (fderiv ℝ f y) h - 2 * t * 1 / 2 * H h h =
        (fderiv ℝ f (y + t • h)) h - (fderiv ℝ f y) h - t * H h h := by ring
    rw [hnum] at hder
    convert (hder.hasDerivWithinAt (s := Icc (0 : ℝ) 1)) using 1; funext q; simp
  have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖g' t‖ ≤ ε * ‖h‖ ^ 2 := by
    intro t ht
    have htpt := hpoint t ⟨ht.1, ht.2.le⟩
    have hdist : dist (y + t • h) x < d := by
      have hhtri := dist_triangle (y + t • h) y x
      have hseg : dist (y + t • h) y = ‖t • h‖ := by simp [dist_eq_norm]
      linarith
    have hprod : (y + t • h, y) ∈ ball (x, x) d := by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt hdist (by linarith)
    have hb' := hdsub hprod
    have hb'' := (ContinuousLinearMap.le_opNorm (fderiv ℝ f (y + t • h) - fderiv ℝ f y - H (t • h)) h)
    simp only [sub_apply, map_smul, smul_apply, smul_eq_mul] at hb''
    change ‖(fderiv ℝ f (y + t • h)) h - (fderiv ℝ f y) h - t * H h h‖ ≤ ε * ‖h‖ ^ 2
    calc
      _ ≤ ‖fderiv ℝ f (y + t • h) - fderiv ℝ f y - H (t • h)‖ * ‖h‖  := by simpa only [map_smul, sub_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs] using hb''
      _ ≤ (ε * ‖t • h‖) * ‖h‖ := by
        gcongr
        simpa [H] using hb'
      _ ≤ ε * ‖h‖ ^ 2 := by
        calc
          _ ≤ (ε * ‖h‖) * ‖h‖ := by gcongr
          _ = _ := by ring
  have hres := norm_image_sub_le_of_norm_deriv_le_segment_01' hg hb
  simpa [g, secondReal, H, Real.norm_eq_abs, div_eq_mul_inv, mul_comm] using hres

end KahlerExtension
