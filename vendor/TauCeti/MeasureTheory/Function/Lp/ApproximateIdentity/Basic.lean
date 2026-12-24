/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Function/Lp/ApproximateIdentity/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Calculus.BumpFunction.Average
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
public import TauCeti.MeasureTheory.Function.Lp.Translation

import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.MetricSpace.HolderNorm
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Smooth approximate identities in `Lᵖ`

Let `φ` be a smooth bump function centred at the origin and normalized to have integral one.
This file defines the corresponding averaging operator on `Lᵖ` by the Bochner integral

`f ↦ ∫ t, φ(t) f(· - t)`

as a continuous linear map of norm at most one, and proves that these operators converge strongly
to the identity when the outer radii of the bumps tend to zero.  The result holds for `1 ≤ p < ∞`,
for functions with values in an arbitrary real Banach space, and for every additive Haar measure
on a finite-dimensional real normed space.

The integral is taken directly in `Lᵖ`.  This avoids choosing pointwise representatives: translation
is continuous in `Lᵖ`, so the average is a Bochner integral of a continuous compactly supported
`Lᵖ`-valued function.  The proof is the standard approximate-identity estimate

`‖∫ φ(t) (f(· - t) - f) dt‖ₚ ≤ sup_{t ∈ supp φ} ‖f(· - t) - f‖ₚ`.

This is the `Lᵖ` convergence input for mollification in Sobolev spaces.  Together with commutation
of mollification and weak differentiation, it approximates both the value and every weak derivative
by the same smooth kernel.

The averaging operator is represented almost everywhere by the classical convolution with
the normalized bump. This formula applies to every `MemLp` representative, with no global
integrability or compact support assumption on the function.

At the infinite exponent, mollifications converge against integrable test fields through
continuous bilinear maps. This weak-star endpoint is obtained by transferring convolution
to the test field and using its strong `L¹` convergence, not by claiming `L^∞` norm convergence.
Local finite-`Lᵖ` convergence only requires `Lᵖ` integrability on a positive thickening of
the set where convergence is measured.

## Main declarations

* `TauCeti.normedBumpLp`: averaging an `Lᵖ` function against a normalized smooth bump, as a
  continuous linear operator on `Lᵖ`.
* `TauCeti.normedBumpLp_apply`: the defining Bochner integral of that operator.
* `TauCeti.normedBumpLp_eq_normedBumpAverageL`: this operator is the normalized-bump average of
  the `Lᵖ` translation action.
* `TauCeti.normedBumpLp_eq_convolutionLp`: this operator is convolution with the normalized bump.
* `TauCeti.normedBumpLp_ae_eq_convolution`: its pointwise representative is the classical
  convolution with the normalized bump.
* `TauCeti.compLpL_normedBumpLp`: this operator commutes with postcomposition by a continuous
  linear map.
* `TauCeti.norm_normedBumpLp_le_one`: this averaging operator is an `Lᵖ` contraction.
* `TauCeti.tendsto_normedBumpLp`: normalized bumps whose radii shrink to zero converge strongly
  to the identity on `Lᵖ`.
* `TauCeti.tendsto_eLpNorm_normed_convolution_sub`: the same convergence for the classical
  convolution of a function in `Lᵖ` with these bumps.
* `TauCeti.tendsto_eLpNorm_apply_normed_convolution_sub`: for a continuous compactly supported
  function, the mollification error stays small in `Lᵖ` after applying a continuous field of
  operators.
* `ContinuousLinearMap.tendsto_integral_bilin_normed_convolution_top`: weak-star convergence
  for bounded fields tested against integrable fields through a continuous bilinear map.
* `TauCeti.tendsto_eLpNorm_normed_convolution_sub_restrict`: finite-`Lᵖ` convergence on a set
  from `Lᵖ` integrability on a positive thickening.
* `TauCeti.normed_convolution_ae_eq_indicator`: on a set `s`, mollifying by a bump of outer
  radius at most `δ` agrees almost everywhere with mollifying the zero extension of the function
  from the `δ`-thickening of `s`.
* `TauCeti.eLpNorm_normed_convolution_restrict_le`: mollification is local, its `Lᵖ` norm on a set
  is at most the `Lᵖ` norm of the function on a thickening by the outer radius.
* `TauCeti.enorm_LpToLpRestrictCLM_normedBumpLp_le`: the same locality for `normedBumpLp`, with
  the norms of the restrictions to `s` and to its thickening.
* `TauCeti.tendsto_eLpNorm_LpToLpRestrictCLM_normedBumpLp_sub`: for functions of time with values
  in `Lᵖ`, mollification by shrinking bumps preserves convergence in `L^q(Lᵖ(s))` on sets `s`,
  given convergence on a thickening of `s`.
* `TauCeti.exists_holderOnWith_eLpNorm_le_tendsto_eLpNorm_sub`: a function in `Lᵖ` on a measurable
  subset of a ball, `2 ≤ p < ∞`, is the `L²` limit on that set of functions Hölder on the ball whose
  `Lᵖ` norms are at most its own.
* `TauCeti.tendsto_lintegral_enorm_normed_convolution_sub`: for an integrable function these
  convolutions converge in `L¹`, written with lower Lebesgue integrals.
* `TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub`: for a locally integrable function
  these convolutions converge in `L¹(K)` on every compact set `K`.
* `TauCeti.tendsto_setLIntegral_enorm_normed_convolution_indicator_sub`: mollifying the zero
  extension of `f` from `U` converges to `f` in `L¹(V)` when `closure V` is compact and inside
  `U`.
* `ContinuousLinearMap.tendsto_setLIntegral_enorm_bilin_normedBump_sub`: mollifying both factors
  of a bilinear product of `Lᵖ` and `Lᵠ` functions converges in `L¹(W)` to the product of the
  limits.

## References

L. C. Evans, *Partial Differential Equations*, Chapter 5, §5.3.1; H. Brezis,
*Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Proposition 4.21.

The pointwise representative formula follows LeanPool's
`RellichKondrachov/L2Compactness/Smoothing.lean`, especially its `smoothFun` and `smoothL2`
constructions, and Tau Ceti's `RepresentationTheory/Compact/Convolution.lean`, especially
`convolutionCLM_toLp_apply`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped Convolution ENNReal

namespace TauCeti

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {mu : Measure E} [mu.IsAddHaarMeasure] {p : ENNReal} [Fact (1 ≤ p)]

/-- Averaging an `Lᵖ` function against the normalized form of a smooth bump centred at zero, as a
continuous linear operator on `Lᵖ`.

The average is a Bochner integral in `Lᵖ`, so it is independent of all choices of pointwise
representative. The restriction `p < ∞` ensures that translation is strongly continuous, hence
that the `Lᵖ`-valued integrand is integrable; that integrability is what makes the average
additive, and the operator is a contraction by `TauCeti.norm_normedBumpLp_le_one`.

Completeness of `F` is not part of the definition, exactly as for `MeasureTheory.average` and
`convolution`: the Bochner integral is formed in whatever normed space is at hand, and it is `0`
unless that space is complete. So this operator is the advertised average of the translates of
its argument precisely when `F` is a Banach space, which is the setting of
`TauCeti.tendsto_normedBumpLp`; the contraction bound holds in either case. -/
def normedBumpLp (hp : p ≠ ∞) (phi : ContDiffBump (0 : E))
    (mu : Measure E) [mu.IsAddHaarMeasure] : Lp F p mu →L[ℝ] Lp F p mu :=
  normedBumpAverageL phi mu (mu.translateLp p) (Measure.continuous_translateLp hp)

/-- The defining Bochner-integral formula for `normedBumpLp`. -/
theorem normedBumpLp_apply (hp : p ≠ ∞) (phi : ContDiffBump (0 : E)) (f : Lp F p mu) :
    normedBumpLp hp phi mu f =
      ∫ t, phi.normed mu t • mu.translateLp p (-t) f ∂mu := by
  exact normedBumpAverageL_apply (F := Lp F p mu) phi mu (mu.translateLp p)
    (Measure.continuous_translateLp hp) f

/-- Averaging against a normalized bump is convolution with the normalized bump, as an operator
on `Lᵖ`. -/
theorem normedBumpLp_eq_convolutionLp (hp : p ≠ ∞) (phi : ContDiffBump (0 : E)) :
    normedBumpLp (F := F) hp phi mu = convolutionLp hp (phi.normed mu) mu := by
  ext1 f
  rw [normedBumpLp_apply, convolutionLp_apply hp phi.integrable_normed]

/-- The `Lᵖ` approximate identity is represented almost everywhere by the usual pointwise
convolution of any `MemLp` representative. -/
theorem normedBumpLp_ae_eq_convolution (hp : p ≠ ∞)
    (phi : ContDiffBump (0 : E)) {f : E → F} (hf : MemLp f p mu) :
    normedBumpLp hp phi mu (hf.toLp f) =ᵐ[mu] phi.normed mu ⋆[lsmul ℝ ℝ, mu] f := by
  rw [normedBumpLp_eq_convolutionLp]
  exact convolutionLp_ae_eq_convolution hp phi.integrable_normed hf

/-- **Smooth approximate identity in `Lᵖ`.** Let `phi i` be normalized smooth bumps centred at
zero. If their outer radii tend to zero, then averaging any `f ∈ Lᵖ` against these bumps converges
to `f` in the `Lᵖ` norm.

The hypothesis `p < ∞` is used to obtain strong translation continuity in this general setting, and
`F` is assumed complete so that the `Lᵖ`-valued Bochner integral defining the average is the limit
of its approximating sums. No positivity or normalization hypotheses are exposed because they are
already supplied by `ContDiffBump.normed`. -/
theorem tendsto_normedBumpLp [CompleteSpace F] {I : Type*} {l : Filter I}
    (hp : p ≠ ∞) {phi : I → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun i ↦ (phi i).rOut) l (nhds 0)) (f : Lp F p mu) :
    Tendsto (fun i ↦ normedBumpLp hp (phi i) mu f) l (nhds f) := by
  simpa only [normedBumpLp, Measure.translateLp_zero] using
    tendsto_normedBumpAverageL (F := Lp F p mu) hphi mu (mu.translateLp p)
      (Measure.continuous_translateLp hp) f

/-- **Mollification converges in `Lᵖ`.** For `f ∈ Lᵖ` with `1 ≤ p < ∞` and normalized smooth bumps
`phi i` centred at zero whose outer radii tend to zero, the classical convolutions
`(phi i).normed mu ⋆ f` converge to `f` in `Lᵖ`. This is `TauCeti.tendsto_normedBumpLp` read on
functions rather than on `Lᵖ` classes. -/
theorem tendsto_eLpNorm_normed_convolution_sub [CompleteSpace F] {I : Type*} {l : Filter I}
    (hp : p ≠ ∞) {phi : I → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun i ↦ (phi i).rOut) l (nhds 0)) {f : E → F} (hf : MemLp f p mu) :
    Tendsto (fun i ↦ eLpNorm ((phi i).normed mu ⋆[lsmul ℝ ℝ, mu] f - f) p mu) l (nhds 0) := by
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
    (tendsto_normedBumpLp hp hphi (hf.toLp f))).congr fun i ↦ eLpNorm_congr_ae ?_
  filter_upwards [normedBumpLp_ae_eq_convolution hp (phi i) hf, hf.coeFn_toLp]
    with x h₁ h₂
  rw [Pi.sub_apply, Pi.sub_apply, h₁, h₂]

section Bilinear

open scoped Topology

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

end Bilinear

end TauCeti
