/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Function/Lp/Norm.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Sets.Opens
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Data.ENNReal.Inv

/-!
# Norm inequalities in `Lᵖ` spaces

This file contains norm estimates for `Lᵖ` functions derived from almost-everywhere pointwise
bounds.

## Main declarations

* `MeasureTheory.Lp.normLp`: the pointwise norm `x ↦ ‖f x‖` bundled as an element of `Lp ℝ p μ`;
  for `1 ≤ p` it is `1`-Lipschitz (`MeasureTheory.Lp.lipschitzWith_normLp`).
* `MeasureTheory.Lp.norm_le_add_of_ae_norm_le`: an `Lᵖ` norm bound from pointwise domination by a
  two-term linear combination; `MeasureTheory.Lp.norm_le_add_add_of_ae_norm_le` and
  `MeasureTheory.Lp.norm_le_add_add_add_of_ae_norm_le` are the three- and four-term forms.
* `MeasureTheory.Lp.ofReal_norm_add_mul_norm` and `MeasureTheory.memLp_of_eLpNorm_add_mul_ne_top`:
  the cost `‖g‖ + t ‖h‖` of a pair of `Lᵖ` functions in terms of `eLpNorm`, and a pair of
  functions of finite cost `‖f₀‖_{p₀} + t ‖f₁‖_{p₁}`, `t > 0`, lies in `L^{p₀} × L^{p₁}`.
* `MeasureTheory.MemLp.monotoneOn_setIntegral_ball_inter_norm_sq`: for `g ∈ L²(U)`, the `L²` mass
  of `g` on `ball z t ∩ H` is nondecreasing in the radius while the ball stays inside `U`.
* `MeasureTheory.L1.norm_eq_integral_of_nonneg`: the norm of a nonnegative real `L¹` function is
  its integral.
* `MeasureTheory.MemLp.eLpNorm_le_mul_of_ae_le_majorant_of_integral_nonpos`: an a.e. power
  majorant with nonpositive integral bounds the finite-exponent seminorm of an a.e. strongly
  measurable `g` by that of `f ∈ Lᵖ`.
* `MeasureTheory.Lp.integral_norm_rpow_eq_norm_rpow`: for `0 < p < ∞`, the integral of the `p`-th
  power of the pointwise norm of an `Lᵖ` function is the `p`-th power of its `Lᵖ` norm.
* `MeasureTheory.Lp.norm_add_rpow_add_mul_norm_sub_rpow_le_mul_of_forall`: a two-point bound
  `‖a + b‖ ^ p + δ ‖a - b‖ ^ p ≤ C (‖a‖ ^ p + ‖b‖ ^ p)` holds for all `f g : Lp E p μ`.
* `MeasureTheory.Lp.integral_norm_sq_eq_norm_sq`: the integral of the squared pointwise
  norm of an `L²` function is its squared `L²` norm.
* `MeasureTheory.Lp.norm_sq_eq_integral_of_ae_eq`: the same for any function almost everywhere
  equal to the class.
* `MeasureTheory.Lp.eNorm_rpow_eq_lintegral` and `MeasureTheory.Lp.eNorm_rpow_two_eq_lintegral`:
  the same identities for the extended norm and the lower integral of an `Lᵖ` function.
* `MeasureTheory.Lp.eLpNorm_rpow_eq_lintegral_lintegral`: for an `Lᵖ`-valued function `g`, the
  `p`-th power of its `Lᵖ` seminorm is the iterated lower integral of `‖g x y‖ₑ ^ p`.
* `MeasureTheory.Lp.integral_norm_mul_norm_le`: Cauchy–Schwarz, `∫ ‖f‖ ‖g‖ ≤ ‖f‖₂ ‖g‖₂` for
  `L²` functions.
* `MeasureTheory.MemLp.norm_toLp_sq`: the same for the class of a square-integrable function.
* `MeasureTheory.integral_norm_sq_eq_toReal_eLpNorm_sq`: the integral of the squared pointwise
  norm of any a.e. strongly measurable function is its squared `L²` seminorm, as a real number.
* `MeasureTheory.integral_norm_sq_eq_toReal_lintegral_enorm` and
  `MeasureTheory.integral_sq_eq_toReal_lintegral_enorm`: the integral of `‖f‖²` (and `f²` for
  real-valued `f`) is the real part of `∫⁻ ‖f‖ₑ²` for any a.e. strongly measurable function;
  `MeasureTheory.MemLp.ofReal_integral_norm_sq_eq_lintegral_enorm`: for `f ∈ L²` the two
  integrals agree, `ENNReal.ofReal (∫ ‖f‖²) = ∫⁻ ‖f‖ₑ²`.
* `MeasureTheory.MemLp.eLpNorm_two_eq_ofReal_sqrt_integral`: the `L²` seminorm of a
  square-integrable function is the square root of the integral of its squared norm.
* `MeasureTheory.MemLp.eLpNorm_two_le_ofReal_mul_sqrt`: `∫ ‖g‖² ≤ M² c` with `0 ≤ M` bounds
  the `L²` seminorm of `g` by `M √c`.
* `MeasureTheory.tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub`: L² convergence implies
  convergence of the integral of the squared norm.
* `MeasureTheory.integral_norm_sq_le_three_mul`: `∫ ‖f₁ + f₂ + f₃‖² ≤ 3 (∫ ‖f₁‖² + ∫ ‖f₂‖² +
  ∫ ‖f₃‖²)` for `f₁, f₂, f₃ ∈ L²`.
* `MeasureTheory.integral_norm_sq_le_sq_mul_of_norm_le`: `‖f‖ ≤ c ‖g‖` almost everywhere gives
  `∫ ‖f‖² ≤ c² ∫ ‖g‖²`, and `MeasureTheory.memLp_clm_apply_and_integral_norm_sq_le` is its instance
  for operators bounded by `c` applied to `f`.
* `LipschitzWith.tendsto_integral_norm_sub_sq`: if `∫ ‖f i - g‖² → 0` with eventually integrable
  integrands, then the Bochner integrals `∫ ‖T (f i) - T g‖²` tend to `0` for Lipschitz `T`.
* `MeasureTheory.Lp.dist_le_of_ae_dist_le_top`: an almost everywhere bound of the pointwise
  distance of two `L∞` classes bounds their `L∞` distance; conversely, their `L∞` distance bounds
  the pointwise distance almost everywhere (`MeasureTheory.Lp.ae_dist_le_dist_top`).
* `ContinuousLinearMap.ae_dist_le_opNorm_top`: a bounded operator `T` into `L∞` satisfies
  `dist (T a x) (T b x) ≤ ‖T‖ * dist a b` for almost every `x`.
* `MeasureTheory.lpNorm_congr_ae`: the `Lᵖ` norm of a function depends only on its almost
  everywhere class.
* `MeasureTheory.Lp.norm_eq_lpNorm_of_ae_eq`: the norm of an element of `Lᵖ(ν)` is the `Lᵖ` norm of
  any representative.
* `MeasureTheory.Lp.memLp_of_restrict_coe_opens_top` and
  `MeasureTheory.Lp.norm_eq_lpNorm_of_restrict_coe_opens_top`: an element of `Lᵖ` over the whole
  space, written as the top open set, is an `Lᵖ` function for the measure itself, with the same
  norm.
* `MeasureTheory.eLpNorm_restrict_coe_opens_top` and
  `MeasureTheory.integral_restrict_coe_opens_top`: the `eLpNorm` and the integral of a function for
  the restriction of a measure to the top open set are those for the measure itself.
* `MeasureTheory.lpNorm_le_norm_of_ae_eq_of_le`: for `ν ≤ ν'`, the `Lᵖ(ν)` norm of a
  representative of an element of `Lᵖ(ν')` is at most its norm.
* `MeasureTheory.Lp.ae_norm_le_norm_top`: an `L∞` function is bounded almost everywhere by its
  norm, for any measure.
* `MeasureTheory.Lp.norm_toLp_memLp_top_const_le`: the `L∞` class of a constant `c` has norm at
  most `‖c‖`.
* `MeasureTheory.Lp.norm_le_norm_top_of_ae_eq_of_continuousAt`: when the measure is positive on
  open sets, a representative of an `L∞` class is bounded by its norm at every point where it is
  continuous.
* `MeasureTheory.Lp.ae_eq_max_min_norm_top`: a representative of a real `L∞` class agrees almost
  everywhere with its truncation to `[-‖f‖, ‖f‖]`.
* `MeasureTheory.Lp.measure_lt_norm_ne_zero`: every level strictly below the `L∞` norm is
  exceeded on a set of nonzero measure.
* `MeasureTheory.Lp.exists_measurableSet_mul_norm_lt_norm_apply_measure_lt_top`: on a σ-finite
  measure space, every nonnegative level strictly below the `L∞` norm of an operator-valued
  function is witnessed at a single vector on a measurable set of positive finite measure.
* `MeasureTheory.Lp.integral_norm_le_mul_norm`: on a finite measure space, the `L¹` norm of an
  `Lᵖ` function, `1 ≤ p`, is at most `μ(univ)^{1 - 1/p}` times its `Lᵖ` norm.
* `MeasureTheory.MemLp.integral_norm_le_mul_eLpNorm`: the same bound for a function in `Lᵖ`.
* `MeasureTheory.Lp.norm_integral_le_of_ae_norm_le_mul`: the resulting bound on the integral of a
  function dominated pointwise by a multiple of the norm of an `Lᵖ` function.
* `MeasureTheory.Lp.setIntegral_norm_sq_le_norm_sq`: so its integral over a subset of the set it
  lives on is at most its squared `L²` norm.
* `MeasureTheory.MemLp.norm_toLp_le_of_ae_bound`: on a finite measure space, a function in `Lᵖ`
  bounded almost everywhere in norm by `C ≥ 0` has `Lᵖ` norm at most
  `measureUnivNNReal μ ^ p.toReal⁻¹ * C`.
* `MeasureTheory.MemLp.norm_toLp_le_of_eLpNorm_le`: an `eLpNorm` bound `‖g‖_q ≤ B ‖u‖_p` against
  a representative `u` of `v ∈ Lᵖ` is the norm bound `‖g‖ ≤ B ‖v‖`, with `g` read in `L^q`.
* `MeasureTheory.memLp_and_toReal_eLpNorm_le_of_eLpNorm_le_mul`: a bound `‖g‖_p ≤ K ‖f‖_p` with
  `‖f‖_p ≤ N` puts `g` in `Lᵖ`, with `‖g‖_p ≤ K N` as a real number.
* `TauCeti.Lp.isBounded_range_of_ae_bound` and `TauCeti.isBounded_range_toLp_of_ae_bound`: on a
  finite measure space, a family in `Lᵖ` (`1 ≤ p`) with a uniform almost-everywhere pointwise norm
  bound has bounded range.
* `MeasureTheory.setIntegral_norm_indicator_pow`: `∫_t ‖1_s g‖ᵖ = ∫_{t ∩ s} ‖g‖ᵖ` for a
  measurable set `s` and `p ≠ 0`.
* `MeasureTheory.MemLp.norm_toLp_le_measureReal_rpow_mul`: on a set `s` of finite measure, a
  function bounded by `M` has `Lᵖ(s)` norm at most `μ(s)^{1/p} M`, `1 ≤ p < ∞`.
* `MeasureTheory.Lp.norm_le_of_ae_eq_of_forall_norm_le`: an `Lᵖ` class, `p = ∞` included, bounded by
  `M ≥ 0` and vanishing off a set `s` of finite measure has norm at most `μ(s)^{1/p} M`.
* `MeasureTheory.memLp_and_eLpNorm_le_of_norm_le_add`: a function vanishing off a measurable set
  `s` and dominated there by `c₁ ‖g₁‖ + c₂ ‖g₂‖` with `g₁, g₂ ∈ Lʳ(s)` lies in `Lʳ`, with the
  matching norm bound.
* `MeasureTheory.Lp.exists_ae_eq_norm_le_sum_of_subset_iUnion`: classes in `Lᵖ` on finitely many
  sets with a common representative glue to a class on any set they cover, with norm at most the
  sum of their norms.
* `MeasureTheory.Lp.norm_le_mul_norm_of_ae_eq_smul`: multiplying an `Lᵖ` class by a function
  bounded by `C` multiplies its norm by at most `C`.
* `MeasureTheory.eLpNorm_smul_const`: the `Lᵖ` seminorm of `t ↦ f t • x`, for a scalar function `f`
  and a fixed vector `x`, is `‖f‖_p ‖x‖`.
* `MeasureTheory.Lp.eLpNorm_smul_add_le` and `MeasureTheory.Lp.eLpNorm_smul_neg`: for any weight
  `w`, the weighted seminorm `‖w g‖_p` of `g ∈ Lᵖ` is subadditive for `1 ≤ p` and invariant under
  negation.
* `MeasureTheory.Lp.eLpNorm_smul_const_smul` and `MeasureTheory.Lp.eLpNorm_smul_sum_nsmul_le`:
  the weighted seminorm scales by `‖a‖` under `g ↦ a g`, and for `1 ≤ p` it is at most
  `∑ᵢ Cᵢ ‖w gᵢ‖_p` on a finite sum `∑ᵢ Cᵢ gᵢ` with multiplicities `Cᵢ ∈ ℕ`.
* `MeasureTheory.MemLp.eLpNorm_rpow_toReal_eq_enorm_integral`: for `0 < q < ∞`, the `q`-th power of
  the `L^q` norm of `f` is the norm of the integral of `‖f‖ ^ q`.
* `MeasureTheory.integral_norm_rpow_le_toReal_rpow_of_eLpNorm_le`: for `0 < p`, `‖f‖_p ≤ B < ∞`
  gives `∫ ‖f‖ ^ p ≤ B ^ p`.
* `MeasureTheory.memLp_of_ae_tendsto_of_eLpNorm_le`: an almost everywhere limit of functions
  bounded in `Lᵖ` is in `Lᵖ`.
* `MeasureTheory.memLp_top_inv_of_ae_le_norm` and
  `MeasureTheory.memLp_top_inv_sub_of_ae_le_norm_sub`: an almost-everywhere strongly measurable
  function into a normed division ring bounded away from zero (or from a scalar `z`) almost
  everywhere has essentially bounded reciprocal (`MemLp · ∞ μ`).
-/

public section

namespace MeasureTheory.Lp

open scoped ENNReal

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}

end MeasureTheory.Lp

namespace TauCeti

open MeasureTheory
open scoped ENNReal NNReal

end TauCeti

namespace MeasureTheory

open Filter
open scoped ENNReal NNReal Topology

/-- For `0 < p < ∞`, the integral of the `p`-th power of the pointwise norm of an `Lᵖ` function
is the `p`-th power of its `Lᵖ` norm. -/
theorem Lp.integral_norm_rpow_eq_norm_rpow {alpha F : Type*} [MeasurableSpace alpha]
    {m : Measure alpha} [NormedAddCommGroup F] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (f : Lp F p m) :
    ∫ x, ‖f x‖ ^ p.toReal ∂m = ‖f‖ ^ p.toReal := by
  have h_nonneg : 0 ≤ ∫ x, ‖f x‖ ^ p.toReal ∂m :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal hp0 hp (Lp.aestronglyMeasurable f),
    ← Real.rpow_mul h_nonneg, inv_mul_cancel₀ (ENNReal.toReal_pos hp0 hp).ne', Real.rpow_one]

/-- **Integrating a two-point bound.** If
`‖a + b‖ ^ p + δ * ‖a - b‖ ^ p ≤ C * (‖a‖ ^ p + ‖b‖ ^ p)` for all `a b : F`, then the same bound
holds for all `f g : Lp F p m`. -/
theorem Lp.norm_add_rpow_add_mul_norm_sub_rpow_le_mul_of_forall {alpha F : Type*}
    [MeasurableSpace alpha] {m : Measure alpha} [NormedAddCommGroup F] {p : ℝ≥0∞} {δ C : ℝ}
    (hC : ∀ a b : F, ‖a + b‖ ^ p.toReal + δ * ‖a - b‖ ^ p.toReal ≤
      C * (‖a‖ ^ p.toReal + ‖b‖ ^ p.toReal))
    (f g : Lp F p m) :
    ‖f + g‖ ^ p.toReal + δ * ‖f - g‖ ^ p.toReal ≤ C * (‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal) := by
  -- For `p = 0` and `p = ∞` every power is `1`, and the bound is `hC 0 0`.
  rcases eq_or_ne p.toReal 0 with h0 | h0
  · simpa [h0] using hC 0 0
  obtain ⟨hp0, hp_top⟩ := ENNReal.toReal_ne_zero.1 h0
  have hint (h : Lp F p m) : Integrable (fun x ↦ ‖h x‖ ^ p.toReal) m :=
    (Lp.memLp h).integrable_norm_rpow hp0 hp_top
  have hnorm (h : Lp F p m) : ‖h‖ ^ p.toReal = ∫ x, ‖h x‖ ^ p.toReal ∂m :=
    (Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top h).symm
  rw [hnorm (f + g), hnorm (f - g), hnorm f, hnorm g, ← integral_const_mul,
    ← integral_add (hint _) ((hint _).const_mul _), ← integral_add (hint _) (hint _),
    ← integral_const_mul]
  refine integral_mono_ae ((hint _).add ((hint _).const_mul _))
    (((hint _).add (hint _)).const_mul _) ?_
  filter_upwards [Lp.coeFn_add f g, Lp.coeFn_sub f g] with x hadd hsub
  simpa only [hadd, hsub, Pi.add_apply, Pi.sub_apply] using hC (f x) (g x)

/-- The integral of the squared pointwise norm of an `L²` function is its squared `L²` norm. -/
theorem Lp.integral_norm_sq_eq_norm_sq {alpha F : Type*} [MeasurableSpace alpha]
    {m : Measure alpha} [NormedAddCommGroup F] (f : Lp F 2 m) :
    ∫ x, ‖f x‖ ^ 2 ∂m = ‖f‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    Lp.integral_norm_rpow_eq_norm_rpow (by norm_num) (by norm_num) f

/-- The squared `L²` norm of the class of a square-integrable function is the integral of its
squared pointwise norm. -/
theorem MemLp.norm_toLp_sq {alpha F : Type*} [MeasurableSpace alpha] {m : Measure alpha}
    [NormedAddCommGroup F] {f : alpha → F} (hf : MemLp f 2 m) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂m := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- L² convergence implies convergence of the integral of the squared norm, for any measure
and any normed additive group of values. -/
theorem tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub {α F ι : Type*}
    [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α} {f : α → F}
    {g : ι → α → F} {l : Filter ι} (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (ht : Tendsto (fun i ↦ eLpNorm (g i - f) 2 μ) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, ‖g i x‖ ^ 2 ∂μ) l (𝓝 (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  have hLp : Tendsto (fun i ↦ (hg i).toLp (g i)) l (𝓝 (hf.toLp f)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [Lp.edist_toLp_toLp] using ht
  simpa only [MemLp.norm_toLp_sq] using hLp.norm.pow 2

section Restrict

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F] {g : X → F}
  {s t : Set X}

end Restrict

section Smul

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]

end Smul

section IntegralRpow

variable {α 𝕜 : Type*} {mα : MeasurableSpace α} {μ : Measure α} [RCLike 𝕜]

end IntegralRpow

section OperatorNorm
variable {α 𝕜 E F : Type*} [MeasurableSpace α] {μ : Measure α} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

end OperatorNorm
section Inv

variable {α 𝕜 : Type*} [MeasurableSpace α] [NormedDivisionRing 𝕜] {μ : Measure α}

end Inv

end MeasureTheory
