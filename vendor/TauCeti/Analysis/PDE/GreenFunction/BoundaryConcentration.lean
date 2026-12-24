/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/PDE/GreenFunction/BoundaryConcentration.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.PDE.GreenFunction.Ball

/-!
# Boundary concentration of the Poisson kernel of the ball

For a point approaching the unit sphere from inside the ball, the Poisson kernel has
vanishing integral on every part of the sphere a fixed positive distance from that point.
This is the concentration estimate needed to recover continuous boundary data from the
Poisson integral, once its total mass is known to be one.

The estimate is the elementary far-field half of the approximate-identity argument in
L. C. Evans, *Partial Differential Equations*, Section 2.2.4.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set Filter

variable {n : ℕ}

/-- Far from a boundary point `z`, the Poisson kernel is bounded by its vanishing
numerator divided by a denominator depending only on the separation distance. -/
theorem ballPoissonKernel_le_of_dist_le_half_of_le_dist {x z : EuclideanSpace ℝ (Fin n)}
    {delta : ℝ} (hdelta : 0 < delta) (hx : ‖x‖ ≤ 1)
    (hnear : dist x z ≤ delta / 2)
    {y : EuclideanSpace ℝ (Fin n)} (hfar : delta ≤ dist y z) :
    ballPoissonKernel n x y ≤
      (1 - ‖x‖ ^ 2) /
        ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          (delta / 2) ^ n) := by
  by_cases hn : n = 0
  · subst n
    simp [ballPoissonKernel_def]
  have hvol := volume_real_unitBall_pos n
  have hnorm : delta / 2 ≤ ‖x - y‖ := by
    rw [← dist_eq_norm]
    have htri := dist_triangle y x z
    rw [dist_comm y x] at htri
    linarith [dist_comm y z]
  have hpow : (delta / 2) ^ n ≤ ‖x - y‖ ^ n :=
    pow_le_pow_left₀ (by positivity) hnorm _
  have hnum : 0 ≤ 1 - ‖x‖ ^ 2 := by
    nlinarith [norm_nonneg x]
  rw [ballPoissonKernel_def]
  exact div_le_div_of_nonneg_left hnum (by positivity)
    (mul_le_mul_of_nonneg_left hpow (by positivity))

end TauCeti

end
