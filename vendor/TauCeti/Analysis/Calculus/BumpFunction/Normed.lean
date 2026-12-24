/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/BumpFunction/Normed.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Integrals and bounds against normalized smooth bumps

For every measure, `f.normed μ` is integrable and supported in the open ball of radius
`f.rOut`. If the normalizing integral vanishes or is undefined, the normalized bump is zero.
A bound on the distance between two functions on that ball bounds the distance between
their weighted integrals if their difference is a.e. strongly measurable
(`ContDiffBump.dist_integral_normed_smul_le`).

Now let `f` be a smooth bump centred at `c` in a finite-dimensional real normed space, with
a locally finite measure positive on nonempty open sets. Its normalized
form `f.normed μ` is continuous with compact support, so it makes every continuous function
integrable. Since it vanishes off the closed ball of radius `f.rOut` around `c`, an integral against
it may be taken over that compact ball, with the pullback of `μ`, which is a finite measure. There
`f.normed μ` still has integral one and averages constants to themselves.

This file also supplements Mathlib's `ContDiffBump.normed` API with set-integral formulas,
half-space integrals, and scale-sharp pointwise bounds against an additive Haar measure `μ`, and
specializes them to `(TauCeti.ballBump x₀ hρ).normed μ`, which is supported in
`Metric.closedBall x₀ (ρ / 2) ⊆ Metric.ball x₀ ρ` and satisfies the scale-sharp bound
`‖(TauCeti.ballBump x₀ hρ).normed μ y‖ ≤ C * ρ ^ (-finrank ℝ E)` with `C` independent of `x₀`
and `ρ`.

The measure `f.normedMeasure μ` with density `f.normed μ` against `μ` is a probability measure
concentrated on that closed ball, and integrating against it is integrating against `f.normed μ`.

As the outer radius tends to zero, the value of the normalized bump at its centre tends to
infinity, since its integral is one over a ball of vanishing measure.

## Main declarations

* `ContDiffBump.integrable_normed'`, `ContDiffBump.hasCompactSupport_normed'`: integrability
  and, in finite dimension, compact support for arbitrary measures.
* `ContDiffBump.integrable_normed_smul`: bump-weighted continuous functions are integrable.
* `ContDiffBump.integrable_normed_mul_id`, `ContDiffBump.integral_normed_mul_id`,
  `ContDiffBump.integral_normed_mul_sub`: a centered real bump has zero first moment,
  so its average of `t ↦ x - t` equals `x`.
* `ContDiffBump.integral_closedBall_normed_smul`: bump-weighted integrals over the closed ball of
  radius `f.rOut` are integrals over the whole space.
* `ContDiffBump.integral_closedBall_normed_smul_const`: over that closed ball, the normalized bump
  averages a constant to itself.
* `ContDiffBump.normedMeasure`: the probability measure with density `f.normed μ`, with
  `ContDiffBump.integral_normedMeasure`, `ContDiffBump.integrable_normedMeasure_iff` and
  `ContDiffBump.ae_mem_closedBall_normedMeasure`.
* `ContDiffBump.tendsto_normed_center_atTop`: normalized bumps with outer radii tending to zero
  tend to infinity at their centre.
* `ContDiffBump.setIntegral_normed`: for a locally finite measure `μ` positive on nonempty open
  sets, integrating `f.normed μ` over any superset of `Metric.closedBall c f.rOut` yields `1`.
* `ContDiffBump.integral_abs_normed_add_mul_le`,
  `ContDiffBump.abs_integral_normed_add_mul_sub_one_le`: perturbing `f.normed μ` (for `f` centred
  at `0`) by a continuous linear form `ℓ` to `(1 + ℓ) * f.normed μ` changes its integral by at most
  `‖ℓ‖ * f.rOut` and keeps the integral of its absolute value at most `1 + ‖ℓ‖ * f.rOut`.
* `ContDiffBump.setIntegral_normed_halfSpace`: integrating `f.normed μ` (for `f` centered at `0`)
  over the closed half-space `{y : E | 0 ≤ L y}` defined by any nonzero `L : E →L[ℝ] ℝ` yields
  `1 / 2`.
* `ContDiffBump.measure_closedBall_le_ofReal_of_integral_le`: a measure `ν` with
  `∫ f dν ≤ M ∫ f dμ`, for an additive Haar measure `μ`, gives `closedBall c f.rIn` measure at most
  `M f.rOut ^ finrank ℝ E μ (closedBall 0 1)`.
* `ContDiffBump.norm_normed_le`: explicit `O(f.rOut ^ (-finrank ℝ E))` pointwise bound on
  `f.normed μ` when `f.rOut ≤ K * f.rIn`.
* `TauCeti.tsupport_normed_ballBump_subset_ball`, `TauCeti.norm_normed_ballBump_le`,
  `TauCeti.exists_norm_normed_ballBump_le`: support containment inside `Metric.ball x₀ ρ` and
  explicit `O(ρ ^ (-finrank ℝ E))` pointwise bound for `(ballBump x₀ hρ).normed μ`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ContDiff Topology

namespace ContDiffBump

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [MeasurableSpace E] {c : E} (f : ContDiffBump c)

/-- Normalization cannot enlarge the support, even when the normalizing integral vanishes. -/
theorem support_normed_subset (μ : Measure E) :
    Function.support (f.normed μ) ⊆ ball c f.rOut := by
  rw [← f.support_eq]
  exact fun t ht h ↦ ht (by simp [normed_def, h])

variable {μ : Measure E}

end

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {c : E} (f : ContDiffBump c) (μ : Measure E) [IsLocallyFiniteMeasure μ]
  [μ.IsOpenPosMeasure]

/-- Bump-weighted continuous functions are integrable. -/
theorem integrable_normed_smul {g : E → G} (hg : Continuous g) :
    Integrable (fun x ↦ f.normed μ x • g x) μ :=
  (f.continuous_normed.smul hg).integrable_of_hasCompactSupport
    f.hasCompactSupport_normed.smul_right

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

section AddHaar

end AddHaar

end ContDiffBump

namespace TauCeti

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [MeasurableSpace E] (μ : Measure E)

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)

end TauCeti
