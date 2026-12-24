/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/PDE/FundamentalSolution/Euclidean/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
public import TauCeti.Analysis.InnerProductSpace.NormPow
public import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# The Newtonian kernel away from dimension two

For `n = 1` and `3 ≤ n`, this file defines the Newtonian kernel for the negative Laplacian on
`EuclideanSpace ℝ (Fin n)`:

`Gₙ(x) = (n (n - 2) ωₙ)⁻¹ ‖x‖²⁻ⁿ`,

where `ωₙ` is the volume of the Euclidean unit ball.  It proves the full Fréchet derivative
formula and the pointwise equation `Δ Gₙ = 0` away from the pole, together with translated
versions for a pole at an arbitrary point.  Although `Gₙ` is harmonic away from the origin, it
has no harmonic extension across it: it tends to `+∞` there for `n ≥ 3`, and it is not
differentiable there for `n = 1`.  The dimension-one specialization is `-|x| / 2` and
the dimension-three specialization recovers the classical kernel `1 / (4π‖x‖)`.  The planar
kernel is the logarithmic one, `TauCeti.planarNewtonianKernel`.

The normalization and formulas follow Evans, *Partial Differential Equations*, Section 2.2.
The distributional identity `-Δ Gₙ = δ₀` is proved from the derivative formula here in
`TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian`.

## Main declarations

* `TauCeti.newtonianKernel`: the normalized kernel in dimension `n = 1` or `n ≥ 3`.
* `TauCeti.continuous_newtonianKernel_of_le_two`: for `n ≤ 2` the kernel is continuous.
* `TauCeti.hasFDerivAt_newtonianKernel`: its derivative away from the origin.
* `TauCeti.newtonianKernel_nonneg`, `TauCeti.inv_mul_measureReal_ball_pos`: the signs of the
  kernel and of its normalizing coefficient for `n ≥ 3`.
* `TauCeti.newtonianKernel_smul_sub_le`: along a ray, the kernel with a pole of smaller norm
  decreases.
* `TauCeti.norm_fderiv_newtonianKernel`: the `‖x‖ ^ (1 - n)` operator norm of that derivative.
* `TauCeti.laplacian_newtonianKernel`: the pointwise equation `Δ Gₙ = 0` away from the origin.
* `TauCeti.not_harmonicAt_zero_of_eventuallyEq_newtonianKernel`: the pole is not removable; no
  function harmonic at the origin agrees with `Gₙ` on a punctured neighbourhood of it.
* `TauCeti.harmonicAt_newtonianKernel_sub`: harmonicity of the kernel with a translated pole.
* `TauCeti.newtonianKernel_one`, `TauCeti.newtonianKernel_three`: the familiar one- and
  three-dimensional formulas.
-/

public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace Laplacian MeasureTheory Metric Topology

open scoped RealInnerProductSpace

/-- The Newtonian kernel for the negative Laplacian on `ℝⁿ`.

For `n = 1` and `3 ≤ n`, this normalization is the fundamental solution.  For `3 ≤ n` the
exponent `2 - n` is negative, and Lean's convention for a negative real power of zero makes the
kernel take the value zero at the pole.  In dimensions zero and two the normalizing constant is
`0⁻¹ = 0`, so the kernel vanishes identically.  Results that need a particular dimensional
regime state it as a hypothesis rather than carrying it in the definition. -/
def newtonianKernel (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((n : ℝ) * ((n : ℝ) - 2) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
    ‖x‖ ^ (2 - (n : ℝ))

/-- The defining formula for the Newtonian kernel.  The body of `TauCeti.newtonianKernel` is not
`@[expose]`d, so this is the form in which other modules reach the definition. -/
theorem newtonianKernel_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    newtonianKernel n x =
      ((n : ℝ) * ((n : ℝ) - 2) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
      ‖x‖ ^ (2 - (n : ℝ)) := by
  rw [newtonianKernel]

/-- The Newtonian kernel is measurable. -/
@[fun_prop]
theorem measurable_newtonianKernel (n : ℕ) : Measurable (newtonianKernel n) := by
  rw [funext (newtonianKernel_def n)]
  fun_prop

/-- The totalized Newtonian kernel takes the value zero at its pole. -/
@[simp]
theorem newtonianKernel_zero (n : ℕ) :
    newtonianKernel n 0 = 0 := by
  rcases eq_or_ne n 2 with rfl | hn
  · norm_num [newtonianKernel]
  · have hexp : 2 - (n : ℝ) ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast hn.symm)
    simp [newtonianKernel, Real.zero_rpow hexp]

/-- In dimension two the normalizing constant of the Newtonian kernel is `0⁻¹ = 0`, so the totalized
kernel `TauCeti.newtonianKernel 2` is the zero function. -/
@[simp]
theorem newtonianKernel_two : newtonianKernel 2 = 0 :=
  funext fun y ↦ by simp [newtonianKernel_def]

/-- In dimension zero the Euclidean space is a single point, the pole, so the totalized kernel
`TauCeti.newtonianKernel 0` is the zero function. -/
@[simp]
theorem newtonianKernel_dim_zero : newtonianKernel 0 = 0 :=
  funext fun x ↦ by rw [Subsingleton.elim x 0, newtonianKernel_zero, Pi.zero_apply]

/-- The Fréchet derivative of the Newtonian kernel away from its pole. -/
theorem hasFDerivAt_newtonianKernel (n : ℕ) (hn : n ≠ 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt (newtonianKernel n)
      ((-(((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹) *
        ‖x‖ ^ (-(n : ℝ))) • innerSL ℝ x) x := by
  have hfun : newtonianKernel n = fun y ↦
      ((n : ℝ) * ((n : ℝ) - 2) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
      ‖y‖ ^ (2 - (n : ℝ)) := by rfl
  rw [hfun]
  refine ((hasFDerivAt_norm_rpow_of_ne (2 - (n : ℝ)) hx).const_mul
    (((n : ℝ) * ((n : ℝ) - 2) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹)).congr_fderiv ?_
  have hn0 : (n : ℝ) ≠ 0 := by
    cases n with
    | zero => exact (hx (Subsingleton.elim x 0)).elim
    | succ n => positivity
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast hn)
  have hvol := (volume_real_unitBall_pos n).ne'
  have hexp : (2 - (n : ℝ)) - 2 = -(n : ℝ) := by ring
  rw [hexp]
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  field_simp
  ring

/-- In dimensions `n ≥ 3` the Newtonian kernel tends to `+∞` at its pole. -/
theorem tendsto_newtonianKernel_nhdsNE_zero_atTop (n : ℕ) (hn : 3 ≤ n) :
    Tendsto (newtonianKernel n) (𝓝[≠] (0 : EuclideanSpace ℝ (Fin n))) atTop := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hC : 0 < ((n : ℝ) * ((n : ℝ) - 2) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ :=
    inv_pos.2 (by have : 0 < (n : ℝ) - 2 := by linarith
                  have := volume_real_unitBall_pos n
                  positivity)
  have hpow : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (2 - (n : ℝ)))
      (𝓝[≠] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith)).comp tendsto_norm_nhdsNE_zero
  rw [funext (newtonianKernel_def n)]
  exact hpow.const_mul_atTop hC

/-- Away from dimension two and dimension zero, the Newtonian kernel is not differentiable at its
pole: it is unbounded there in dimensions `n ≥ 3`, but takes the value `0` at the origin, and it is
a multiple of the norm in dimension one. -/
theorem not_differentiableAt_newtonianKernel_zero (n : ℕ) (hn : n ≠ 2) (hn0 : n ≠ 0) :
    ¬DifferentiableAt ℝ (newtonianKernel n) (0 : EuclideanSpace ℝ (Fin n)) := by
  intro h
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  have hω := volume_real_unitBall_pos n
  rcases (by omega : n = 1 ∨ 3 ≤ n) with rfl | h3
  · obtain ⟨c, hc0, hfun⟩ : ∃ c : ℝ, c ≠ 0 ∧
        newtonianKernel 1 = fun y : EuclideanSpace ℝ (Fin 1) ↦ c * ‖y‖ := by
      refine ⟨(((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 2) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin 1)) 1))⁻¹, ?_, ?_⟩
      · norm_num
        exact hω.ne'
      · funext y
        rw [newtonianKernel_def]
        norm_num
    rw [hfun] at h
    refine not_differentiableAt_norm_zero (EuclideanSpace ℝ (Fin 1)) ?_
    simpa only [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] using h.const_mul c⁻¹
  · have hc : Tendsto (newtonianKernel n) (𝓝[≠] (0 : EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
      simpa using h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_newtonianKernel_nhdsNE_zero_atTop n h3) _ hc

/-- The Fréchet derivative of the Newtonian kernel as a continuous linear functional. At the pole,
where the kernel is not differentiable (or the space is trivial), both sides are `0`. -/
theorem fderiv_newtonianKernel (n : ℕ) (hn : n ≠ 2) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (newtonianKernel n) x =
      (-(((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹) *
        ‖x‖ ^ (-(n : ℝ))) • innerSL ℝ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_ne n 0 with rfl | hn0
    · ext v
      rw [Subsingleton.elim v 0]
      simp
    · rw [fderiv_zero_of_not_differentiableAt (not_differentiableAt_newtonianKernel_zero n hn hn0)]
      simp
  · exact (hasFDerivAt_newtonianKernel n hn hx).fderiv

/-- The derivative of the Newtonian kernel evaluated in a direction. -/
theorem fderiv_newtonianKernel_apply (n : ℕ) (hn : n ≠ 2)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (newtonianKernel n) x v =
      -(((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        ‖x‖ ^ (-(n : ℝ)) * ⟪x, v⟫_ℝ) := by
  rw [fderiv_newtonianKernel n hn x]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

/-- The operator norm of the derivative of the Newtonian kernel decays like `‖x‖ ^ (1 - n)`. -/
@[simp]
theorem norm_fderiv_newtonianKernel (n : ℕ) (hn : n ≠ 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖fderiv ℝ (newtonianKernel n) x‖ =
      ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        ‖x‖ ^ (1 - (n : ℝ)) := by
  have hn0 : n ≠ 0 := by
    intro hn
    subst n
    exact hx (Subsingleton.elim x 0)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsplit : ‖x‖ ^ (1 - (n : ℝ)) = ‖x‖ ^ (-(n : ℝ)) * ‖x‖ := by
    rw [sub_eq_add_neg, add_comm, Real.rpow_add hnorm, Real.rpow_one]
  rw [fderiv_newtonianKernel n hn x, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
    abs_mul, abs_neg, abs_inv, abs_of_pos (mul_pos hnpos (volume_real_unitBall_pos n)),
    abs_of_pos (Real.rpow_pos_of_pos hnorm _), hsplit]
  ring

/-- In dimension one the Newtonian kernel is `-|x| / 2`, whose second derivative is `-δ₀`. -/
theorem newtonianKernel_one (x : EuclideanSpace ℝ (Fin 1)) :
    newtonianKernel 1 x = -‖x‖ / 2 := by
  rw [newtonianKernel_def,
    volume_real_ball_of_finrank_eq_one finrank_euclideanSpace_fin 0 zero_le_one]
  norm_num
  ring

end TauCeti

end
