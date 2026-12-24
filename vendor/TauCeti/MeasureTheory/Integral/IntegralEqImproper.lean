/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Integral/IntegralEqImproper.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Derivatives of improper tail integrals

For an integrable function `f` on `(a, ∞)`, its tail integral `t ↦ ∫ s in Ioi t, f s`
has strict derivative `-f t` at each `t > a` where `f` is continuous. If `f` is continuous on
the whole ray, the derivative identity also gives a formula for every higher iterated
derivative. These results apply to Banach-space-valued integrands and support differential
closure arguments for improper integrals.

For a real function `g` integrable on `(x, ∞)`, with tail integral
`Ψ v = ∫ u in Ioi v, g u`, and `F` differentiable with continuous derivative `f`, the product
`g * f ∘ Ψ` is integrable on `(x, ∞)` (`MeasureTheory.IntegrableOn.mul_comp_integral_Ioi`) with
integral `F (Ψ x) - F 0` (`MeasureTheory.IntegrableOn.integral_Ioi_mul_comp_integral_Ioi`). For
integrability it suffices that `f` be continuous on `[-A, A]` for `A = ∫ u in Ioi x, ‖g u‖`, since
`Ψ` takes values there on `[x, ∞)` (`MeasureTheory.IntegrableOn.integral_Ioi_mem_Icc`). In
particular the integral of `g * Ψ ^ k` is `Ψ x ^ (k + 1) / (k + 1)`
(`MeasureTheory.IntegrableOn.integral_Ioi_mul_pow_integral_Ioi`) and that of `g * exp Ψ` is
`exp (Ψ x) - 1` (`MeasureTheory.IntegrableOn.integral_Ioi_mul_exp_integral_Ioi`).
If `f` is only integrable on each `(y, ∞)` with `y > a` and continuous on `(a, ∞)`, the tail
integral still has derivative `-f x` at every `x > a`
(`MeasureTheory.hasDerivAt_integral_Ioi_of_continuousOn`).
The tail integral of a function nonnegative on `(a, ∞)` is antitone there
(`MeasureTheory.antitoneOn_integral_Ioi`). If `f` is continuous from the right at `a` and `f`
and its derivative `f'` on `(a, ∞)` are both integrable on `(a, ∞)`, then
`∫ x in Ioi a, f' x = -f a`
(`MeasureTheory.integral_Ioi_of_hasDerivAt_of_integrableOn`).

For a compactly supported `C¹` map `u` on a real normed space, integrating its derivative along a
ray from `w` recovers `-u w` (`HasCompactSupport.integral_Ioi_fderiv_apply_ray`). For a compactly
supported `C¹` function `ψ` on `ℝ`, the function `x ↦ x ψ' x` is integrable
(`HasCompactSupport.integrable_id_mul_deriv`) and integration by parts gives `∫ x ψ' x = -∫ ψ`
(`HasCompactSupport.integral_id_mul_deriv_eq_neg_integral`). Such a `ψ`, with values in a normed
space, satisfies `2 ‖ψ x‖ ≤ ∫ ‖ψ'‖` (`HasCompactSupport.two_mul_eNorm_le_lintegral_eNorm_deriv`),
by Mathlib's bound `‖ψ x‖ ≤ ∫_{(-∞, x]} ‖ψ'‖` applied to `ψ` and to `t ↦ ψ (-t)`. With values in
a real inner product space, applying this to `‖ψ‖²` gives `‖ψ x‖² ≤ ∫ ‖ψ‖ ‖ψ'‖`
(`HasCompactSupport.eNorm_sq_le_lintegral_eNorm_mul_eNorm_deriv`). For general
Banach-space-valued integrands, `TauCeti.integral_comp_add_mul_left_Ioi'` records the affine
change of variables `y = c + b * x` (`0 < b`) on `Ioi a`, and
`TauCeti.integral_comp_add_right_Ioi` and `TauCeti.integrableOn_Ioi_comp_add_right_iff` move
the integral and integrability on `Ioi a` under a translation `t ↦ t + c`. Splitting `(c, ∞)` at
two points bounds the norm of an integral over it by the integrals of majorants of its integrand
on the three pieces (`TauCeti.norm_integral_Ioi_le_of_three_pieces`).

The integrals of a function integrable on a strip `ℝ × T` over the rectangles `[a i, b i] × T`
converge to its integral over the strip as `a i → -∞` and `b i → ∞`
(`TauCeti.tendsto_setIntegral_Icc_prod`). Likewise the rectangles `[a, b i] × T` exhaust the
half-strip `[a, ∞) × T` as `b i → ∞` (`TauCeti.tendsto_setIntegral_Icc_prod_setIntegral_Ici_prod`).

If nonnegative functions `f` and `g` satisfy `∫_{φ i} f ≤ ∫_{φ i} g + e i` along an exhaustion `φ`
with errors `e i → 0`, and `g` is integrable, then `f` is integrable with `∫ f ≤ ∫ g`
(`MeasureTheory.AECover.integrable_and_integral_le_of_setIntegral_le_add`). For the truncations
`[-n, n] × T` of a strip `ℝ × T` this is
`TauCeti.integrableOn_univ_prod_and_setIntegral_le_of_setIntegral_Icc_prod_le_add`; a nonnegative
function whose integrals over the truncations are eventually bounded is integrable on the strip
(`TauCeti.integrableOn_univ_prod_of_setIntegral_Icc_prod_le`).

The preimages of the balls `closedBall x₀ (r i)` under a continuous map exhaust the space as the
radii `r i` tend to infinity (`TauCeti.aecover_preimage_closedBall`), so the integrals of an
integrable function over them converge to its integral. A nonnegative function whose integrals over
these preimages converge as the radii `r i` tend to infinity has the limit as its integral
over the whole space (`TauCeti.lintegral_ofReal_eq_of_tendsto_setIntegral_closedBall`). For
example, the plane `ℝ × ℝ` is exhausted by the Euclidean discs `{‖w‖ ≤ r}` of `ℂ`.

For an order-connected set `s ⊆ ℝ` (an interval) and a function integrable on each tail
`(x, ∞) ∩ s` with `x ∈ s`, the tail integrals tend to `0` as `x` tends to the right end of `s`
within `s`, that is along the image `map (↑) atTop` of the filter `atTop` on the subtype `s`
(`TauCeti.tendsto_setIntegral_Ioi_inter_map_val_atTop`); dually, the integrals over
`(-∞, x) ∩ s` tend to `0` along `map (↑) atBot`
(`TauCeti.tendsto_setIntegral_Iio_inter_map_val_atBot`).

For a function integrable on a set `Δ`, excising a shrinking closed ball around a point `ξ` that
is null for `μ.restrict Δ` recovers `∫ z in Δ, h z ∂μ` as `ε → 0⁺`
(`MeasureTheory.IntegrableOn.tendsto_integral_sdiff_closedBall_nhdsGT`).

For improper interval integrals on a ray `[a, ∞)`,
`MeasureTheory.LocallyIntegrableOn.tendsto_intervalIntegral_sub` shifts the lower endpoint between
any two points of `[a, ∞)`, while
`TauCeti.tendsto_intervalIntegral_zero_of_not_locallyIntegrableOn_Ici` records the
`intervalIntegral.integral_undef` collapse when local integrability fails.

## References

* Mathlib's `intervalIntegral.integral_Ioi_sub_Ioi'`,
  `intervalIntegral.integral_hasStrictDerivAt_right`,
  `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` and
  `HasCompactSupport.integral_Ioi_deriv_eq`.
-/

public section

open Set Filter intervalIntegral
open scoped Topology

namespace MeasureTheory.IntegrableOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {f : ℝ → E} {a t : ℝ}

section Real

variable {g : ℝ → ℝ} {x : ℝ}

end Real

end MeasureTheory.IntegrableOn

namespace MeasureTheory

end MeasureTheory

section Ray

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Integrating the derivative of a compactly supported `C¹` map `u` along the ray from `w` in a
nonzero direction `e` recovers `-u w`. This is the directional form of
`HasCompactSupport.integral_Ioi_deriv_eq`, for the restriction `r ↦ u (w + r • e)` of `u` to the
line through `w` in direction `e`. -/
theorem HasCompactSupport.integral_Ioi_fderiv_apply_ray {u : E → F}
    (hc : HasCompactSupport u) (hu : ContDiff ℝ 1 u) (w : E) {e : E} (he : e ≠ 0) :
    ∫ r in Ioi (0 : ℝ), fderiv ℝ u (w + r • e) e = -u w := by
  have hline : HasCompactSupport fun r : ℝ => u (w + r • e) :=
    hc.comp_isClosedEmbedding
      ((Homeomorph.addLeft w).isClosedEmbedding.comp (isClosedEmbedding_smul_left he))
  have hderiv (r : ℝ) : deriv (fun r : ℝ => u (w + r • e)) r = fderiv ℝ u (w + r • e) e := by
    simpa [Function.comp_def] using
      ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r
        (((hasDerivAt_id' r).smul_const e).const_add w)).deriv
  have h := hline.integral_Ioi_deriv_eq (f := fun r : ℝ => u (w + r • e))
    (hu.comp (by fun_prop : ContDiff ℝ 1 fun r : ℝ => w + r • e)) 0
  simpa only [hderiv, zero_smul, add_zero] using h

end Ray

section IdMulDeriv

open MeasureTheory

variable {ψ : ℝ → ℝ}

end IdMulDeriv

section TwoSided

open MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

end TwoSided

namespace MeasureTheory.AECover

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι} [l.NeBot]
  [l.IsCountablyGenerated] {φ : ι → Set α}

end MeasureTheory.AECover

namespace TauCeti

open MeasureTheory

section Tails

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} {g : ℝ → E}
  {s : Set ℝ}

end Tails

end TauCeti
