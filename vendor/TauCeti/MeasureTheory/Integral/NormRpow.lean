/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Integral/NormRpow.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Integrals of a weakly singular norm power

Let `E` be a finite-dimensional real normed space of dimension `d`.  This file
computes the integral of the kernel `x ↦ ‖x‖ ^ s` on a ball centred at the origin, for every
exponent `s > -d`.  The singularity is locally integrable because the radial Jacobian is
`r ^ (d - 1)`.  For an additive Haar measure `μ` and `R ≥ 0`,

`\int x in ball 0 R, ‖x‖ ^ s ∂μ = d * μ.real (ball 0 1) * (R ^ (d + s) / (d + s))`.

Outside a ball of radius `R > 0` the kernel is integrable exactly when `s < -d`, with
`\int x in (closedBall 0 R)ᶜ, ‖x‖ ^ s ∂μ = d * μ.real (ball 0 1) * (R ^ (d + s) / -(d + s))`.
At the borderline exponent `s = -d` the integral over an annulus `a < ‖x‖ < b` is logarithmic,
`d * μ.real (ball 0 1) * log (b / a)`.

The weakly singular exponent `s = 1 - d` gives the value `d * μ.real (ball 0 1) * R`; this is
the kernel bound used when the straight-segment estimate is averaged over a ball in the proof of
the Poincaré--Wirtinger inequality.  When `d > 1`, the exponents `s = (1 - d) q` with
`q < d / (d - 1)` are the ones met in Hölder's inequality against the Riesz potential in Morrey's
inequality.  When `d = 1`, the kernel is constant and imposes no upper bound on `q`.
For `s > 1 - d` the integral over `ball x r` is `o(r)`, so a function `f` dominated by
`C ‖x - y‖ ^ s` near `x` has `∫_{B(x, r)} ‖f‖ = o(r)`, i.e. `r⁻¹ ∫_{B(x, r)} ‖f‖` tends to `0`: the
smallness at a point under which the point is removable for weak derivatives.

On the real line, a pole may also sit off the line: for `e ∈ ℂ` and `s > -1`, the kernel
`x ↦ |x - e| ^ s` has finite lower integral over every closed interval, since for `s ≤ 0` it is
at most `|x - Re e| ^ s`.

## Main declarations

* `TauCeti.integrableOn_norm_rpow_ball`: integrability on a centred ball, and
  `TauCeti.integrableOn_norm_rpow_ball_iff`: its converse on a nontrivial space.
* `TauCeti.integrable_norm_rpow_mul_of_support_subset_ball`: the kernel times a bounded cutoff
  supported in a centred ball is integrable on the whole space.
* `TauCeti.integral_norm_rpow_ball`: the exact radial integral.
* `TauCeti.tendsto_inv_mul_setIntegral_norm_ball_of_ae_norm_le_mul_norm_sub_rpow`: a function
  dominated by `C ‖x - y‖ ^ s`, `s > 1 - d`, has `∫_{B(x, r)} ‖f‖ = o(r)`, i.e.
  `r⁻¹ ∫_{B(x, r)} ‖f‖ → 0`.
* `TauCeti.integrableOn_norm_rpow_compl_closedBall_iff`,
  `TauCeti.memLp_norm_rpow_compl_closedBall_iff`: integrability and `Lᵖ` membership outside a
  ball, `TauCeti.integrableAtFilter_norm_rpow_cobounded`: integrability at infinity for
  `s < -d`, and `TauCeti.integral_norm_rpow_compl_closedBall`: the exact integral there for
  `s < -d`.
* `MeasureTheory.Measure.not_integrable_norm_sub_rpow`: a power of the distance to a point is
  never integrable over the whole space, for an additive Haar measure on a nontrivial space.
* `TauCeti.integrableOn_norm_sub_rpow_ball_iff_integrableOn_norm_rpow_ball`,
  `TauCeti.integrableOn_norm_sub_rpow_ball`: translation equivalence and integrability after
  translation.
* `TauCeti.integral_norm_sub_rpow_ball`: the exact integral with any centre.
* `TauCeti.integral_norm_sub_inv_ball`: the exact integral of `‖x - y‖⁻¹` over a ball centred
  at `x`, in dimension at least two.
* `TauCeti.integrable_norm_sub_rpow_mul_norm_and_integral_le`: for `-d < s ≤ 0`, the potential
  `∫ ‖x - t‖ ^ s ‖κ t‖ dt` of a bounded integrable function `κ` is bounded uniformly in the pole
  `x`.
* `TauCeti.integrableOn_annulus_norm_sub_rpow`: every power of the distance to the centre is
  integrable on an annulus.
* `TauCeti.integral_annulus_norm_rpow_neg_finrank`,
  `TauCeti.integral_annulus_norm_sub_rpow_neg_finrank`: at the critical exponent `s = -d`, the
  integral over the annulus `a < ‖x‖ < b` is `d * μ.real (ball 0 1) * log (b / a)`, with any
  centre.
* `TauCeti.locallyIntegrable_norm_sub_rpow`: local integrability after translation.
* `TauCeti.integrable_norm_rpow_smul`: for `s > -d`, `‖x‖ ^ s ψ(x)` is integrable for every
  continuous compactly supported `ψ`.
* `TauCeti.setLIntegral_closedBall_enorm_sub_rpow`: the lower integral with any centre, over a
  closed ball.
* `TauCeti.lintegral_setLIntegral_enorm_sub_rpow_le`: an upper bound
  `n μ(B(0, 1)) D ^ (n + s) / (n + s) · ν A` for the integral over a set of centres `p` of the
  potential `∫ x in A, ‖x - p‖ ^ s dν` of an s-finite measure `ν`.
* `TauCeti.ae_enorm_le_ofReal_mul_enorm_sub_rpow_of_norm_le`: off-diagonal real-norm domination
  `‖f y‖ ≤ C * ‖x - y‖ ^ s` on a measurable set implies `∀ᵐ y, ‖f y‖ₑ ≤ ofReal C * ‖x - y‖ₑ ^ s`
  under any null-singleton measure.
* `TauCeti.setLIntegral_enorm_sub_rpow_le_of_mem_closure`,
  `TauCeti.setIntegral_norm_sub_rpow_le_of_mem_closure`: diameter bounds on any bounded set for
  poles in its closure and exponents `s > -d`, together with divergence `= ∞` at interior poles for
  `s ≤ -d` (`TauCeti.setLIntegral_enorm_sub_rpow_eq_top_of_mem_interior`).
* `TauCeti.setLAverage_ball_enorm_sub_rpow_lt_top`,
  `TauCeti.setLAverage_ball_enorm_sub_rpow_eq_top`: the average over a ball about the pole is
  finite for `s > -d` and infinite for `s ≤ -d`.
* `TauCeti.integral_norm_sub_rpow_one_sub_finrank_le`: the translated-ball bound, for `s = 1 - d`.
* `TauCeti.memLp_div_pow_compl_closedBall_iff` and
  `TauCeti.memLp_div_sub_pow_compl_closedBall_iff`: `a / (z - c) ^ m` is in `Lᵖ` off a disc
  centred at `c` exactly when `2 < m p`.
* `Bornology.IsBounded.memLp_of_ae_norm_le_mul_norm_sub_rpow`: on a bounded set, a function
  dominated almost everywhere by `C ‖x - y‖ ^ s` is `Lʳ` for every finite `r` with `-d < s r`.
* `Bornology.IsBounded.memLp_norm_inv_restrict`, `TauCeti.not_memLp_norm_inv_closedBall`:
  `‖x‖⁻¹` is `Lʳ` on bounded sets for `r < dim E`, and not near the origin for `r ≥ dim E`.
* `TauCeti.not_memLp_norm_rpow_neg_smul`: if `‖χ‖ = 1` near the origin, `‖x‖ ^ (-b) χ(x)` is not
  `L^q` when `dim E ≤ b q`.
* `Bornology.IsBounded.memLp_norm_rpow_restrict`,
  `Bornology.IsBounded.memLp_norm_rpow_restrict_iff`: `‖x‖ ^ s` is `Lᵖ` on a bounded
  neighbourhood of the origin exactly when `-d < s p`.
* `TauCeti.not_memLp_id`: on a nontrivial finite-dimensional space with an additive Haar measure,
  the identity map does not belong to global `Lᵖ` for any nonzero exponent `p`.
* `Complex.setLIntegral_closedBall_enorm_ofReal_sub_rpow_lt_top`: for `e ∈ ℂ` and `s > -1`,
  `∫⁻ x in closedBall c R, ‖(x : ℂ) - e‖ₑ ^ s < ∞` over the real line.

## References

The statements and radial proof are adapted from Scott Armstrong and Julia Kempe's Apache-2.0
`scottnarmstrong/DeGiorgi/DeGiorgi/Poincare.lean`, commit
`4c1b3077d3782b24065184df4ba59501b2e56fc7`, lines 750--870.  The formulation here uses an
arbitrary additive Haar measure and Mathlib's `MeasureTheory.integral_fun_norm_addHaar`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal

/-- Translation invariance reducing integrability of `y ↦ ‖x - y‖ ^ s` on `ball x R` to
integrability of `z ↦ ‖z‖ ^ s` on `ball 0 R`. -/
theorem integrableOn_norm_sub_rpow_ball_iff_integrableOn_norm_rpow_ball {E : Type*}
    [SeminormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd E] {μ : Measure E}
    [μ.IsAddLeftInvariant] {s R : ℝ} (x : E) :
    IntegrableOn (fun y : E => ‖x - y‖ ^ s) (ball x R) μ ↔
      IntegrableOn (fun z : E => ‖z‖ ^ s) (ball 0 R) μ := by
  have hpre : (fun z : E => x + z) ⁻¹' ball x R = ball (0 : E) R := by ext z; simp [mem_ball]
  rw [← (measurePreserving_add_left μ x).integrableOn_comp_preimage
    (measurableEmbedding_addLeft x), hpre]
  simp only [Function.comp_def, sub_add_cancel_left, norm_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {mu : Measure E} [mu.IsAddHaarMeasure]

/-- The kernel `x ↦ ‖x‖ ^ s` is integrable on every ball centred at the origin when
`-dim E < s`. -/
theorem integrableOn_norm_rpow_ball {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s) {R : ℝ} :
    IntegrableOn (fun x : E => ‖x‖ ^ s) (ball 0 R) mu := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hs0 : 0 < s := by simpa [Module.finrank_zero_of_subsingleton] using hs
    simp only [norm_of_subsingleton, Real.zero_rpow hs0.ne']
    exact integrableOn_zero
  refine integrableOn_ball_of_norm_le_rpow (μ := mu) Module.finrank_pos
    (C := 1) (α := -s) (by linarith) ?_ ?_
  · filter_upwards with x
    rw [neg_neg, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  · exact (by fun_prop : Measurable fun x : E => ‖x‖ ^ s).aestronglyMeasurable

/-- The kernel with pole `x` and exponent `s > -dim E` is integrable on every ball centred
at `x`. -/
theorem integrableOn_norm_sub_rpow_ball {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s) (x : E)
    {R : ℝ} : IntegrableOn (fun y : E => ‖x - y‖ ^ s) (ball x R) mu :=
  (integrableOn_norm_sub_rpow_ball_iff_integrableOn_norm_rpow_ball x).2
    (integrableOn_norm_rpow_ball hs)

/-- The kernel with pole `x` and exponent `s > -dim E` is locally integrable. -/
theorem locallyIntegrable_norm_sub_rpow {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s) (x : E) :
    LocallyIntegrable (fun y : E => ‖x - y‖ ^ s) mu := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball x
  exact (integrableOn_norm_sub_rpow_ball (mu := mu) hs x).mono_set hKR

section Inverse

open scoped ENNReal Topology

end Inverse

end TauCeti

namespace Complex

open MeasureTheory

end Complex

namespace MeasureTheory.Measure

open MeasureTheory Metric

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal

end TauCeti

namespace MeasureTheory.Measure

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory
open scoped ENNReal

end TauCeti
