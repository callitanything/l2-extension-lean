/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Group/Integral.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Integration on groups

Integrating against an inverse measure is equivalent to precomposing the integrand with
inversion. This transports integrals between left and right Haar measures.

For a measure invariant under addition, an integral over a ball can be translated to a ball
about the origin, and the integral of a translate of a function over a ball is the integral of
the function over the translated ball. Only measurability of translations is needed; the measure
need not be an additive Haar measure, and the function need not be integrable. If the measure is
also invariant under negation, the centre of a ball is its barycentre.

For a right-invariant `s`-finite measure `μ`, integrating `z ↦ f (x * g z)` or `z ↦ f (x / g z)`
against an `s`-finite measure `ν` (or over a set `s`) and then `x` against `μ` factors out
`ν univ` (or `ν s`) times `∫⁻ x, f x ∂μ` by Tonelli's theorem and right-translation invariance.

For a group `G` acting jointly measurably on `X` and preserving an `s`-finite measure `μ`, and a
finite measure `ν` on `G`, the translates `(x, g) ↦ F (g • x)` of an integrable `F` are integrable
for `μ.prod ν`, and `∫ (∫ F (g • x) dν(g)) dμ(x) = ν(G) • ∫ F dμ` by Fubini's theorem and
invariance.

For a left-invariant `s`-finite measure `ν` on a group and integrable `A`, `B`, the substitution
`v = u t` in `∫∫ A(u) B(v) dν(u) dν(v)` gives `(∫ A dν) (∫ B dν) = ∫_t ∫_u A(u) B(u t) dν(u) dν(t)`;
this is the first step of Tate's proof of the local functional equation. The same shear gives
Fubini for a convolution of integrable weights tested against an essentially bounded function.
The autocorrelation `t ↦ ∫ g, x g * conj (x (t * g))` of a function against a left-invariant
measure is hermitian.

For a translation-invariant measure, the row and column integrals of a convolution kernel
`k (ξ - ζ)` with integrable `k ≥ 0` all equal `∫ k`; these are the bounds that Schur's test asks
of the kernel.

For a measure invariant under a group action, an integrand invariant under `g` has the same
integral, and the same integrability, on `g • V` as on `V`.

For a left-invariant measure, a function whose left translate by some `g` is `c • f` with `c ≠ 1`
has integral `0`: the integral of a character over a subgroup on which it is nontrivial vanishes.

The integral of the difference `w (· + a) - w` of an integrable function against an
a.e. strongly measurable, essentially bounded function `φ` (that is, `φ ∈ L^∞`) equals the
integral of `w` against `φ (· - a) - φ`, by right-translation invariance. Only right translations
need to be measurable.

## Main declarations

* `TauCeti.integral_comp_add_sub_mul_eq`: moving a translation of an integrable function
  onto an a.e. strongly measurable, essentially bounded function inside an integral.
* `TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add`: translating a ball integral to the
  origin.
* `TauCeti.setIntegral_ball_comp_add_right`: the integral of a translate over a ball is the
  integral over the translated ball.
* `TauCeti.setIntegral_ball_sub_eq_zero`, `TauCeti.setAverage_ball_id`: for a measure invariant
  under translation and negation, the centre of a ball is its barycentre.
* `TauCeti.lintegral_lintegral_mul_right`, `TauCeti.lintegral_lintegral_add_right`,
  `TauCeti.lintegral_lintegral_div_right`, `TauCeti.lintegral_lintegral_sub_right`,
  `TauCeti.lintegral_setLIntegral_mul_right`, `TauCeti.lintegral_setLIntegral_add_right`,
  `TauCeti.lintegral_setLIntegral_div_right`, `TauCeti.lintegral_setLIntegral_sub_right`:
  factoring out the parameter measure when integrating right-translated lower Lebesgue integrals.
* `TauCeti.integrable_smul_prod`, `TauCeti.integral_integral_smul_eq` and their additive versions
  `TauCeti.integrable_vadd_prod`, `TauCeti.integral_integral_vadd_eq`: Fubini's theorem for the
  translates of an integrable function under a measure-preserving action.
* `TauCeti.integral_mul_integral_eq_integral_integral_mul`: the product of two integrals against
  a left-invariant measure as an iterated correlation integral.
* `TauCeti.integral_integral_mul_comp_inv_mul_swap`: Fubini for a convolution of integrable
  weights tested against an essentially bounded function.
* `TauCeti.integral_mul_conj_inv_mul`: the autocorrelation `t ↦ ∫ g, x g * conj (x (t * g))` is
  hermitian for a left-invariant measure.
* `TauCeti.lintegral_ofReal_sub_left_eq_ofReal_integral`,
  `TauCeti.lintegral_ofReal_sub_right_eq_ofReal_integral`: the row and column integrals of a
  convolution kernel.
* `TauCeti.setIntegral_smul_set`, `TauCeti.integrableOn_smul_set_iff`: integrals and
  integrability of an invariant integrand over a translated set.
* `TauCeti.setLIntegral_Ioc_comp_sub_le`: translating by `s ∈ [c, d]` bounds
  `∫⁻ t in Ioc a b, g (t - s) ∂μ` by `∫⁻ u in Icc (a - d) (b - c), g u ∂μ`.
* `TauCeti.integral_eq_zero_of_sum_comp_mul_right_eq_zero`: if right translations by the `m i`
  preserve the measure and the right translates of `F` by them add up to zero, `∫ F = 0`.
* `TauCeti.integral_eq_zero_of_mul_left_eq_smul`, `TauCeti.integral_eq_zero_of_add_left_eq_smul`:
  a function whose left translate by some `g` is `c • f` with `c ≠ 1` has integral `0` against a
  left-invariant measure.

## Attribution

`TauCeti.integral_eq_zero_of_sum_comp_mul_right_eq_zero` is adapted from grh-lean
(https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Adelic/TraceFormula/CoprimeFactors.lean`, a step of
`New.integral_indicator_iwasawaSet_eq_zero`.
-/

public section

open MeasureTheory Metric Set

open scoped ENNReal Pointwise

namespace TauCeti

/-- For a measure invariant under right addition, integrating the translate `y ↦ f (y + a)` over
`ball x₀ R` is integrating `f` over the translated ball `ball (x₀ + a) R`. No integrability
hypothesis is needed. -/
theorem setIntegral_ball_comp_add_right
    {E F : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]
    {μ : Measure E} [μ.IsAddRightInvariant] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x₀ a : E) (R : ℝ) :
    ∫ y in ball x₀ R, f (y + a) ∂μ = ∫ y in ball (x₀ + a) R, f y ∂μ := by
  simpa using ((measurePreserving_add_right μ a).setIntegral_preimage_emb
    (MeasurableEquiv.addRight a).measurableEmbedding f (ball (x₀ + a) R))

/-- For a measure invariant under right addition, the integral over `ball x₀ R` is the integral
over `ball 0 R` of the translate `y ↦ f (y + x₀)`. No integrability hypothesis is needed. -/
theorem setIntegral_ball_eq_setIntegral_ball_zero_add
    {E F : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]
    {μ : Measure E} [μ.IsAddRightInvariant] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x₀ : E) (R : ℝ) :
    ∫ x in ball x₀ R, f x ∂μ = ∫ y in ball (0 : E) R, f (y + x₀) ∂μ := by
  simpa using (setIntegral_ball_comp_add_right f 0 x₀ R).symm

section LIntegral

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  {μ : Measure G} [SFinite μ] [μ.IsMulRightInvariant] {f : G → ℝ≥0∞}

end LIntegral

section ActionFubini

variable {G X E : Type*} [MeasurableSpace G] [MeasurableSpace X] [Group G] [MulAction G X]
  [MeasurableSMul₂ G X] {μ : Measure X} [SFinite μ] [SMulInvariantMeasure G X μ]
  {ν : Measure G} [IsFiniteMeasure ν] [NormedAddCommGroup E] {F : X → E}

end ActionFubini

section Correlation

end Correlation

section ConvolutionKernel

variable {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G] {μ : Measure G}
  {k : G → ℝ}

end ConvolutionKernel

section SMulSet

variable {G α ε E : Type*} [Group G] [MulAction G α] [MeasurableSpace α]
  [MeasurableConstSMul G α] {μ : Measure α} [SMulInvariantMeasure G α μ]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

end SMulSet

section Translation

variable {G 𝕜 : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableConstVAdd Gᵃᵒᵖ G]
  {μ : Measure G} [μ.IsAddRightInvariant] [NormedCommRing 𝕜] [NormedSpace ℝ 𝕜]

end Translation

section TranslationScaling

variable {G 𝕜 E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {μ : Measure G}
  [μ.IsMulLeftInvariant] [NormedDivisionRing 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module 𝕜 E] [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E]

end TranslationScaling

section RightTranslates

variable {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {μ : Measure G}

end RightTranslates

end TauCeti
