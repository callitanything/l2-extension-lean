/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/CauchyKernel.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Planar Cauchy kernel estimates

The complex reciprocal and its norm are locally integrable. Their integrals over a disk admit a
uniform bound in terms of the radius when the pole lies in that disk, and the integral of the
reciprocal over any set is bounded by `2π` plus the measure of the set, uniformly in the pole.
The truncated kernel is in `L^q` for `q < 2`, and compact truncation also gives local `L¹`
continuity as the pole varies. The Cauchy integral of complex data splits into the integrals of
their real and imaginary parts. For a bounded plane set `Δ` and an a.e.-strongly measurable map
`g` that is a.e. bounded on `Δ`, `z ↦ (z - ξ)⁻¹ • g z` is integrable on `Δ`
(`TauCeti.integrableOn_sub_inv_smul_of_isBounded`), and when integrable on `Δ`, excising
`closedBall ξ ε` changes its integral by at most `2π M ε` whenever `‖g‖ ≤ M` a.e. on
`Δ ∩ closedBall ξ ε` (`TauCeti.norm_setIntegral_sdiff_closedBall_sub_integral_sub_inv_smul_le`).
-/

public section

noncomputable section

open Bornology MeasureTheory Metric Set Filter
open scoped Topology

namespace Complex

/-- The kernel `z ↦ (w - z)⁻¹` of the Cauchy transform is locally integrable on `ℂ`. -/
theorem locallyIntegrable_sub_inv (w : ℂ) :
    LocallyIntegrable (fun z : ℂ => (w - z)⁻¹) volume := by
  refine (TauCeti.locallyIntegrable_norm_sub_rpow (mu := volume) (s := -1) (by simp) w).mono
    (measurable_const.sub measurable_id).inv.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.rpow_neg_one]

/-- The Cauchy kernel `z ↦ z⁻¹` is locally integrable on `ℂ`. -/
theorem locallyIntegrable_inv : LocallyIntegrable (fun z : ℂ => z⁻¹) volume := by
  convert (locallyIntegrable_sub_inv 0).neg using 1
  ext z
  simp

end Complex

namespace TauCeti

end TauCeti
