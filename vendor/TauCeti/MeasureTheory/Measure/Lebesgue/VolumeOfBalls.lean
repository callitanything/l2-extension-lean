/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# The real volume of the unit ball

Mathlib computes the volume of a ball in a finite-dimensional real inner product space as an
extended nonnegative real (`InnerProductSpace.volume_ball`). This file records the real volume of
the unit ball in the form `π ^ (d / 2) / Γ(d / 2 + 1)`, where `d` is the dimension, which is the
form used in normalizing constants. It also shows that every finite-dimensional real inner
product space has a closed ball of volume one about the origin, that a ball of radius `r > 0` in
a space of dimension `2 * g` has real volume `(π r²)^g / g!`, that a closed ball of
radius `r` in a one-dimensional space has volume `2 * r`, as does a ball of radius `r ≥ 0` (in
particular, balls and closed balls of radius `r` in `EuclideanSpace ℝ (Fin 1)` have volume `2 * r`),
that a ball of radius `r` in a two-dimensional space has real volume `π * r ^ 2`, that a ball of
radius `r` in `EuclideanSpace ℝ (Fin 3)` has real volume `r ^ 3 * (π * 4 / 3)`, that a ball of
radius `r` in `ℝ × ℝ`, a square of side `2 * r` for the sup norm, has real volume `(2 * r) ^ 2`,
that a disc of radius `r` in `ℂ` has real volume `π * r ^ 2`, so that a constant `c` on it has `L²`
norm `‖c‖ₑ r √π` and a part `r₁ ≤ |w - a| ≤ r₂` of an annulus with `r₂ ≤ R` has real volume at most
`π * R ^ 2`, and that a closed unit disc in `ℂ` has volume `π`.
-/

public section

namespace TauCeti

open MeasureTheory Metric Module Real Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Euclidean unit ball has positive real volume in every dimension. -/
theorem volume_real_unitBall_pos (n : ℕ) :
    0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ENNReal.toReal_pos
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one).ne'
    measure_ball_lt_top.ne

/-- In a one-dimensional real inner product space, a ball of radius `r ≥ 0` has real volume
`2 * r`. -/
theorem volume_real_ball_of_finrank_eq_one (h : finrank ℝ V = 1) (x : V) {r : ℝ}
    (hr : 0 ≤ r) : volume.real (ball x r) = 2 * r := by
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_odd (k := 0) h, h]
  simp [ENNReal.toReal_ofReal hr, mul_comm]

end TauCeti

namespace EuclideanSpace

open MeasureTheory Metric

end EuclideanSpace

namespace Real

open MeasureTheory Metric

end Real

namespace Complex

open MeasureTheory Metric Real

end Complex
