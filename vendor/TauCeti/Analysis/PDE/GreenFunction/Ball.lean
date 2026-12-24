/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/PDE/GreenFunction/Ball.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# The Green kernel and the Poisson kernel of the Euclidean unit ball

This file constructs the Dirichlet Green kernel of the unit ball of `ℝⁿ` by the method of
images.  For a pole `x` in the ball, the corrector

`φˣ(y) = Φ(‖x‖ (y - x*))`, with `x* = x / ‖x‖²`,

is the Newtonian kernel `Φ` with its pole at the reflection of `x` through the unit sphere,
rescaled so that it agrees with `Φ(y - x)` on the sphere.  It is harmonic away from the reflected
pole, in particular on a neighbourhood of the closed ball, so the Green kernel

`G(x, y) = Φ(y - x) - φˣ(y)`

is harmonic in `y` away from the pole and vanishes for `‖y‖ = 1`.  The corrector is written
through the identity `‖‖x‖ y - x / ‖x‖‖² = ‖x‖² ‖y‖² - 2 ⟪x, y⟫ + 1`, whose right-hand side is
defined at `x = 0` as well, where the corrector is the constant value of `Φ` on the unit sphere.

Outside dimension two, the outward normal derivative of `G(x, ·)` on the unit sphere is the
negative of the **Poisson kernel** of the ball,

`K(x, y) = (1 - ‖x‖²) / (n ωₙ ‖x - y‖ⁿ)`,

where `ωₙ` is the volume of the unit ball.  This is the boundary term of Green's representation
formula on the ball, and the kernel of the Poisson integral solving the Dirichlet problem for the
Laplacian there.  For a boundary point `y`, the identity `1 - ‖x‖² = -(2 ⟪y, x - y⟫ + ‖x - y‖²)`
writes `K(·, y)` as a combination of the dipole `⟪y, x - y⟫ ‖x - y‖⁻ⁿ` and the radial power
`‖x - y‖^(2 - n)`, both harmonic away from `y`; so `K(·, y)` is harmonic in its pole away from
`y`, in every dimension.

The kernel is normalized for the negative Laplacian, as `TauCeti.newtonianKernel` is.  In
dimension two that kernel vanishes identically, so the planar case is instead
`TauCeti.planarGreenKernel`, built from the logarithmic kernel.

## Main declarations

* `TauCeti.ballGreenCorrector`: the reflected Newtonian kernel correcting the boundary values.
* `TauCeti.harmonicOnNhd_ballGreenCorrector`: harmonicity of the corrector inside the ball.
* `TauCeti.continuousAt_ballGreenCorrector`, `TauCeti.contDiffOn_ballGreenCorrector`,
  `TauCeti.measurable_ballGreenCorrector`: joint continuity and smoothness off the reflection
  locus `‖x‖ ‖y‖ = 1`, and joint measurability.
* `TauCeti.ballGreenKernel`: the Dirichlet Green kernel of the unit ball.
* `TauCeti.ballGreenKernel_comm`: symmetry of the Green kernel in its two arguments.
* `TauCeti.harmonicAt_ballGreenKernel`: harmonicity in `y` away from the pole.
* `TauCeti.ballGreenKernel_eq_zero_of_norm_eq_one_left`,
  `TauCeti.ballGreenKernel_eq_zero_of_norm_eq_one_right`: vanishing when either argument lies on
  the unit sphere.
* `TauCeti.tendsto_ballGreenKernel_of_norm_eq_one_right`: the kernel tends to `0` at every point
  of the unit sphere.
* `TauCeti.ballGreenKernel_pos`: positivity inside the ball outside dimension two.
* `TauCeti.ballGreenKernel_le_newtonianKernel_sub`: outside dimension one, domination by the
  Newtonian kernel, since the corrector is nonnegative (`TauCeti.ballGreenCorrector_nonneg`).
* `TauCeti.ballGreenCorrector_one`, `TauCeti.ballGreenKernel_one`: in dimension one, the
  corrector is `-|1 - ⟪x, y⟫| / 2`, and the Green kernel is the classical
  `(|1 - ⟪x, y⟫| - ‖y - x‖) / 2`.
* `TauCeti.newtonianKernel_sub_lt_ballGreenKernel_one`: in dimension one, `Φ(y - x) < G(x, y)`
  whenever `⟪x, y⟫ ≠ 1`, so domination fails at every pair of points of the ball;
  `TauCeti.forall_ballGreenKernel_le_newtonianKernel_sub_iff`: the domination holds on the ball
  exactly when `n ≠ 1`.
* `TauCeti.abs_ballGreenKernel_le`: the bound `|G(x, y)| ≤ |Φ(y - x)| + |Φ(z)|`, `‖z‖ = 2`, off the
  diagonal of the ball, from the lower bound `TauCeti.newtonianKernel_le_ballGreenCorrector`.
* `TauCeti.exists_abs_ballGreenKernel_le`: hence `|G(x, y)| ≤ |Φ(x - y)| + C` off the diagonal of
  the ball, for some constant `C`.
* `TauCeti.measurable_ballGreenKernel`: joint measurability.
* `TauCeti.ballPoissonKernel`: the Poisson kernel of the unit ball.
* `TauCeti.ballPoissonKernel_eq_zero_of_norm_eq_one_left`: it vanishes for a pole on the sphere.
* `TauCeti.ballPoissonKernel_le_mul_ballPoissonKernel_zero`,
  `TauCeti.mul_ballPoissonKernel_zero_le_ballPoissonKernel`: on the unit sphere, the comparison of
  the Poisson kernel with pole `x` with the kernel with pole at the centre, the kernel bounds behind
  Harnack's inequality.
* `TauCeti.contDiffOn_ballPoissonKernel`: joint smoothness of the Poisson kernel off the diagonal.
* `TauCeti.harmonicAt_ballPoissonKernel_left`, `TauCeti.harmonicOnNhd_ballPoissonKernel_left`:
  for a boundary point `y`, the Poisson kernel is harmonic in its pole away from `y`.
* `TauCeti.fderiv_ballGreenKernel_normal`: the outward normal derivative of the Green kernel on
  the unit sphere is the negative Poisson kernel outside dimension two.

## References

* L. C. Evans, *Partial Differential Equations*, Section 2.2.4 (Green's function for a ball).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 2.5.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric TopologicalSpace

open scoped RealInnerProductSpace

/-! ### Reflection through the unit sphere -/

section Reflection

variable {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

end Reflection

/-! ### The corrector -/

variable {n : ℕ}

/-! ### The Green kernel -/

/-! ### The Poisson kernel -/

/-- The Poisson kernel of the Euclidean unit ball,

`K(x, y) = (1 - ‖x‖²) / (n ωₙ ‖x - y‖ⁿ)`,

for `x` in the ball and `y` on the unit sphere; `ωₙ` is the volume of the unit ball.  Outside
dimension two, it is the negative outward normal derivative of `ballGreenKernel n x` on the
sphere. -/
def ballPoissonKernel (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - ‖x‖ ^ 2) /
    ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * ‖x - y‖ ^ n)

/-- The defining formula for the Poisson kernel of the unit ball. -/
theorem ballPoissonKernel_def (x y : EuclideanSpace ℝ (Fin n)) :
    ballPoissonKernel n x y =
      (1 - ‖x‖ ^ 2) /
        ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * ‖x - y‖ ^ n) := by
  rw [ballPoissonKernel]

/-- The Poisson kernel of the unit ball vanishes for a pole `x` on the unit sphere. -/
@[simp]
theorem ballPoissonKernel_eq_zero_of_norm_eq_one_left {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) (y : EuclideanSpace ℝ (Fin n)) : ballPoissonKernel n x y = 0 := by
  rw [ballPoissonKernel_def, hx]
  simp

/-- The Poisson kernel of the unit ball is positive for a pole in the open ball and any other
point. -/
theorem ballPoissonKernel_pos {x y : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) (hxy : x ≠ y) :
    0 < ballPoissonKernel n x y := by
  have hn : 0 < n := pos_of_ne_euclideanSpace hxy
  have hω := volume_real_unitBall_pos n
  have hsub : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hx' : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [ballPoissonKernel_def]
  positivity

/-- The Poisson kernel with a pole in the open ball is positive on the unit sphere. -/
theorem ballPoissonKernel_pos_on_sphere (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ < 1)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < ballPoissonKernel n x y := by
  apply ballPoissonKernel_pos hx
  intro h
  have hy : ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere y
  rw [h] at hx
  linarith

/-- The Poisson kernel of the unit ball is smooth, jointly in the pole and the boundary variable,
away from the diagonal. -/
theorem contDiffOn_ballPoissonKernel {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ballPoissonKernel n p.1 p.2) {p | p.1 ≠ p.2} := by
  intro p hp
  have hsub : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
  have hn : (0 : ℝ) < n := by exact_mod_cast pos_of_ne_euclideanSpace hsub
  have hω := volume_real_unitBall_pos n
  have hden : (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * ‖p.1 - p.2‖ ^ n ≠
      0 := by
    have := norm_pos_iff.mpr hsub
    positivity
  simp only [ballPoissonKernel_def]
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.div ?_ ?_ hden)
  · exact contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.comp p contDiffAt_fst)
  · exact contDiffAt_const.mul (((contDiffAt_norm ℝ hsub).comp p
      (contDiffAt_fst.sub contDiffAt_snd)).pow n)

/-- The Poisson kernel is continuous as a function of the boundary point. -/
theorem continuous_ballPoissonKernel_on_sphere (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      ballPoissonKernel n x y) := by
  by_cases hx : ‖x‖ = 1
  · simp only [ballPoissonKernel_eq_zero_of_norm_eq_one_left hx]
    exact continuous_const
  refine (contDiffOn_ballPoissonKernel (n := n) (k := 0)).continuousOn.comp_continuous
    (f := fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      (x, (y : EuclideanSpace ℝ (Fin n))))
    (continuous_const.prodMk continuous_subtypeVal) ?_
  intro y hxy
  exact hx ((congrArg norm hxy).trans (norm_eq_of_mem_sphere y))

/-- The Poisson kernel is integrable over any subset of the sphere. -/
theorem integrableOn_ballPoissonKernel
    (x : EuclideanSpace ℝ (Fin n))
    (s : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    IntegrableOn (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      ballPoissonKernel n x y) s volume.toSphere := by
  have hint : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      ballPoissonKernel n x y) volume.toSphere := by
    simpa only [integrableOn_univ] using
      (continuous_ballPoissonKernel_on_sphere x).continuousOn.integrableOn_compact
        isCompact_univ
  exact hint.integrableOn

/-- For a boundary point `y`, the Poisson kernel splits, away from `y`, into a dipole and a
radial power centred at `y`, using `1 - ‖x‖² = -(2 ⟪y, x - y⟫ + ‖x - y‖²)` on the unit sphere. -/
private theorem ballPoissonKernel_eq_of_norm_eq_one {x y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y‖ = 1) (hxy : x ≠ y) :
    ballPoissonKernel n x y =
      -((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        (⟪(2 : ℝ) • y, x - y⟫_ℝ * ‖x - y‖ ^ (-(n : ℝ)) + ‖x - y‖ ^ (2 - n : ℝ)) := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hnum : 1 - ‖x‖ ^ 2 = -(2 * ⟪y, x - y⟫_ℝ + ‖x - y‖ ^ 2) := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hy, real_inner_comm]
    ring
  have hsplit : ‖x - y‖ ^ (2 - n : ℝ) = ‖x - y‖ ^ 2 * ‖x - y‖ ^ (-(n : ℝ)) := by
    rw [sub_eq_add_neg (2 : ℝ), Real.rpow_add hpos, Real.rpow_two]
  rw [ballPoissonKernel_def, hnum, hsplit, real_inner_smul_left, Real.rpow_neg hpos.le,
    Real.rpow_natCast, div_eq_mul_inv, mul_inv]
  ring

/-- For a point `y` of the unit sphere, the Poisson kernel `x ↦ K(x, y)` is harmonic in its pole
`x` away from `y`, in particular throughout the open unit ball. -/
theorem harmonicAt_ballPoissonKernel_left {x y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ = 1)
    (hxy : x ≠ y) :
    HarmonicAt (fun z ↦ ballPoissonKernel n z y) x := by
  set c := -((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
  have hG : HarmonicAt (fun w : EuclideanSpace ℝ (Fin n) ↦
      c * (⟪(2 : ℝ) • y, w⟫_ℝ * ‖w‖ ^ (-(n : ℝ)) + ‖w‖ ^ (2 - n : ℝ))) (x + -y) := by
    have hw : x + -y ≠ 0 := by rwa [← sub_eq_add_neg, sub_ne_zero]
    have h := ((harmonicAt_inner_mul_norm_rpow_neg_finrank ((2 : ℝ) • y) hw).add
      (harmonicAt_norm_rpow_two_sub_finrank hw)).const_smul (c := c)
    simp only [finrank_euclideanSpace_fin] at h
    exact h
  have heq : (fun z ↦ ballPoissonKernel n z y) =ᶠ[nhds x] fun z ↦
      c * (⟪(2 : ℝ) • y, z + -y⟫_ℝ * ‖z + -y‖ ^ (-(n : ℝ)) + ‖z + -y‖ ^ (2 - n : ℝ)) := by
    filter_upwards [eventually_ne_nhds hxy] with z hz
    rw [← sub_eq_add_neg, ballPoissonKernel_eq_of_norm_eq_one hy hz]
  exact (harmonicAt_congr_nhds heq).2 (harmonicAt_comp_add_right_iff.2 hG)

/-- For a point `y` of the unit sphere, the Poisson kernel `x ↦ K(x, y)` is harmonic on the
complement of `{y}`. -/
theorem harmonicOnNhd_ballPoissonKernel_left {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ = 1) :
    HarmonicOnNhd (fun z ↦ ballPoissonKernel n z y) {y}ᶜ :=
  fun _ hx ↦ harmonicAt_ballPoissonKernel_left hy hx

end TauCeti

end
