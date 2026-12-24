/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Sobolev/WeakDeriv/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

-- This import is public: `TestFunction` supplies `𝓓(Ω, ℝ)`, `Opens`, `lineDeriv`,
-- `LocallyIntegrableOn` and the Bochner integral `∫ … ∂μ` appearing in every statement below.
public import Mathlib.Analysis.Distribution.TestFunction
-- The next two imports are private: integration by parts is used only to prove that a classical
-- derivative is a weak one, and the injectivity of locally integrable functions into distributions
-- only to prove uniqueness, so downstream importers pay for neither.
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.Distribution
-- This import is private: `locallyIntegrableOn_finsetSum` is used only inside the proof of
-- `HasWeakFDerivOn.locallyIntegrableOn_deriv`.
-- This import is private: the inverse Riesz map `toDualSymmL` is used only inside the proof of
-- `HasWeakFDerivOn.locallyIntegrableOn_gradient`.
-- This import is public: directional derivatives of test functions vanish off their support
-- (`TauCeti.lineDeriv_of_notMem_tsupport`), which the files building on this one also use.
-- This import is public: `Gradient` supplies the `∇` of the weak derivative of a test function
-- below, together with the Riesz correspondence `innerSL` in which that statement is phrased.
public import Mathlib.Analysis.Calculus.Gradient.Basic
-- This import is public: `Module.Basis` appears in the hypothesis of
-- `Module.Basis.hasWeakFDerivOn_of_forall`.
public import Mathlib.LinearAlgebra.Basis.Defs
-- This import is private: the standard orthonormal basis is used only inside the proof of
-- `HasWeakLineDerivOn.integral_inner_lineDeriv_eq_neg`.
import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
-- This import is private: the exponent comparison `exists_eLpNorm_le_mul_eLpNorm_of_le` is used
-- only inside the proof of `exists_forall_hasWeakFDerivOn_eLpNorm_le_of_le`.

/-!
# Weak derivatives on an open set

The Sobolev spaces `W^{k,p}(Ω)` of a domain (`TauCeti.W1p`, `TauCeti.Wkp`) are built out of *weak*
derivatives, rather than out of Mathlib's whole-space Bessel-potential scale. This file supplies
the underlying differentiation notion: for an open set `Ω` in a real normed space `E`, a measure
`μ` on `E`, functions `u, u' : E → F` and a direction `v : E`,

`TauCeti.HasWeakLineDerivOn μ Ω u u' v`

says that the codomain `F` is complete, that `u` and `u'` are locally integrable on `Ω`, and that

`∫ (∂_v φ) • u ∂μ = - ∫ φ • u' ∂μ`

for every test function `φ ∈ 𝓓(Ω, ℝ)`; for the intended `μ`, an additive Haar measure, this says
that `u'` represents the distributional derivative `∂_v u` on `Ω` (see *The measure* below). The
bundled test-function type `TestFunction` of `Mathlib/Analysis/Distribution/TestFunction.lean` is
the class of admissible `φ`, so the test objects are exactly the distributional ones;
`TauCeti.hasWeakLineDerivOn_iff` restates the identity in terms of unbundled smooth compactly
supported functions when that is more convenient.

Assembling the directions gives `TauCeti.HasWeakFDerivOn μ Ω u U` for a candidate weak derivative
`U : E → E →L[ℝ] F`, the object whose `Lᵖ` integrability cuts out `W^{1,p}(Ω)`.

Two facts make the notion usable, and both are proved here.

* **Uniqueness.** When `E` is finite-dimensional and carries its Borel σ-algebra, two weak
  derivatives of the same function in the same direction agree almost everywhere on `Ω`, for every
  `μ` (`TauCeti.HasWeakLineDerivOn.ae_eq` and `TauCeti.HasWeakFDerivOn.ae_eq`). This is the
  fundamental lemma of the calculus of variations, consumed from Mathlib as the injectivity of
  the embedding of locally integrable functions into distributions
  (`Distribution.ofFun_injective`). Finite dimension cannot be dropped: in
  infinite dimension every test function is `0`, so for a complete `F` any two functions locally
  integrable on `Ω` are weak derivatives of any `u` locally integrable on `Ω`.
* **Consistency.** For an additive Haar measure `μ` on a finite-dimensional `E` with its Borel
  σ-algebra, a classical derivative that is locally integrable on `Ω` is a weak derivative
  (`TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt`, `TauCeti.hasWeakFDerivOn_of_differentiableOn`),
  by integration by parts. Differentiability alone is not enough: local integrability of `u` and
  of its derivative is part of what it means to have a weak derivative. Local integrability of the
  derivative is a hypothesis of both theorems and of the comparison theorems
  `TauCeti.HasWeakLineDerivOn.ae_eq_lineDeriv` and `TauCeti.HasWeakFDerivOn.ae_eq_fderiv`. Local
  integrability of `u` is a hypothesis of `TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt` only:
  `TauCeti.hasWeakFDerivOn_of_differentiableOn` derives it from the continuity of `u`, and the
  comparison theorems take it from the weak derivative they are given.
  Together with uniqueness this pins the notion down: on a `C¹` function whose derivative is
  locally integrable on `Ω`, the weak derivative is the classical one almost everywhere.

Nothing here assumes that `Ω` is bounded or that its boundary is regular: the weak derivative is a
purely interior notion, and boundary hypotheses enter only with traces and extensions.

## Local integrability

`LocallyIntegrableOn u Ω μ` and `LocallyIntegrableOn u' Ω μ` are part of the definition rather
than side hypotheses on the theorems. That is the textbook statement — a weak derivative is a
relation between two members of `L¹_loc(Ω)` — and in Lean it also guards against junk values:
`MeasureTheory.integral` is `0` on a function that is not integrable, so without these conjuncts
the bare integration-by-parts identity could hold merely because its integrals take that junk
value. When open sets are measurable (`[OpensMeasurableSpace E]`, implied by `[BorelSpace E]`),
local integrability on `Ω` makes both integrands integrable for every test function
(`TestFunction.integrable_smul` and `TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn`),
so neither side of the identity is a junk value. For an arbitrary σ-algebra on `E` the guard is
weaker: a test function need not be measurable, and its integrals can again be junk. Mathlib
guards the same corner in `TestFunction.integralAgainstBilinCLM`, which pairs against a function
only when it is locally integrable on `Ω` and is the zero map otherwise.

The components are projected out by `TauCeti.HasWeakLineDerivOn.completeSpace`,
`TauCeti.HasWeakLineDerivOn.locallyIntegrableOn`,
`TauCeti.HasWeakLineDerivOn.locallyIntegrableOn_deriv` and
`TauCeti.HasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul`, so a proof never has to
unfold the definition.

## The codomain

`CompleteSpace F` is a component of the definition, for the same reason local integrability is.
`MeasureTheory.integral` is *defined* to be `0` on an incomplete codomain, so for an incomplete
`F` the identity above would read `0 = -0` and the predicate would degenerate into local
integrability of `u` and `u'`, making every locally integrable function a weak derivative of every
other. Carrying completeness makes the predicate say what its name claims for every `F`, and
`TauCeti.HasWeakLineDerivOn.completeSpace` recovers the instance — usually as
`have := h.completeSpace` — so the results that consume it, such as the fundamental lemma of the
calculus of variations behind `TauCeti.HasWeakLineDerivOn.ae_eq`, get it from the hypothesis.

## The measure

The defining identity is *not* the distributional derivative for an arbitrary `μ`, and is not
advertised as one. Integrating against `μ` produces the adjoint of `∂_v` relative to `μ`: for a
weighted `μ = volume.withDensity w`, the identity reads `∂_v (w • u) = w • u'` in the sense of
distributions, a condition on `u` and `u'` in which the weight cannot be cancelled: it constrains
`w • u'`, not `u'`, so a constant `u` need not have weak derivative `0`. When `μ` is an additive
Haar measure on a finite-dimensional `E` with its Borel σ-algebra, hence a positive multiple of
Lebesgue measure, the identity says that `u'` represents `∂_v u` as a distribution on `Ω`, and
that is the `μ` out of which `W^{k,p}(Ω)` will be built. This condition is sufficient, not
necessary: the relation only sees `μ` on `Ω` (when open sets are measurable, `μ.restrict Ω`
defines the same relation as `μ`), so Lebesgue measure restricted to `Ω = (0, 1)`, which is not
translation invariant, also gives the usual weak derivative on `(0, 1)`.

Accordingly `[μ.IsAddHaarMeasure]` is a hypothesis of every result below that ties the notion to
the classical derivative: `TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt`,
`TauCeti.hasWeakLineDerivOn_const`, `TauCeti.hasWeakFDerivOn_of_differentiableOn`,
`TauCeti.HasWeakLineDerivOn.ae_eq_lineDeriv` and `TauCeti.HasWeakFDerivOn.ae_eq_fderiv`. It is
carried by those results rather than built into the definition, following Mathlib's own treatment
of `MeasureTheory.convolution`, whose definition takes a bare `μ` and whose group-invariance
hypotheses sit on the lemmas that need them: locality, linearity and almost-everywhere uniqueness
are true of the adjoint relation for every `μ`, and stating them for a Haar measure only would
weaken them for no gain.

## Main declarations

* `TauCeti.HasWeakLineDerivOn`: `u'` is a weak derivative of `u` in the direction `v` on `Ω`,
  relative to `μ`.
* `TauCeti.HasWeakFDerivOn`: `U` is a weak (Fréchet) derivative of `u` on `Ω`.
* `TauCeti.HasWeakLineDerivOn.completeSpace`, `TauCeti.HasWeakLineDerivOn.locallyIntegrableOn`,
  `TauCeti.HasWeakLineDerivOn.locallyIntegrableOn_deriv` and
  `TauCeti.HasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul`: the components of the
  definition.
* `TauCeti.HasWeakFDerivOn.locallyIntegrableOn_deriv`: in finite dimension, a weak Fréchet
  derivative is locally integrable as an operator-valued function.
* `TauCeti.hasWeakLineDerivOn_iff`: the unbundled restatement of the defining identity.
* `TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn`: the integrability fact, next to
  Mathlib's `TestFunction.integrable_smul`, that makes the defining integrals honest.
* `TauCeti.integrable_fderiv_smul_of_locallyIntegrableOn`: the same fact with the derivative of
  the test function written as `fderiv`.
* `TauCeti.setIntegral_smul_eq_integral_smul` and
  `TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul`: a test function on `Ω` and its
  directional derivative vanish off `Ω`, so the defining integrals may equivalently be taken over
  `Ω`.
* `TauCeti.HasWeakLineDerivOn.mono` and `TauCeti.HasWeakFDerivOn.mono`: a weak derivative on `Ω`
  is one on every smaller open set.
* `TauCeti.exists_forall_hasWeakFDerivOn_eLpNorm_le_of_le`: on an open set of finite measure, a
  common `Lᵖ` bound for weak derivatives of a family gives a common `Lᵠ` bound for every `q ≤ p`.
* `TauCeti.HasWeakLineDerivOn.congr_ae` and `.congr_ae_deriv`, together with their
  `TauCeti.HasWeakFDerivOn` counterparts: the notion only sees the function and its weak
  derivative up to almost-everywhere equality on `Ω`.
* `TauCeti.HasWeakLineDerivOn.of_restrict`: a weak derivative for the restriction of `μ` to a
  measurable set containing `Ω` is one for `μ`.
* `TauCeti.HasWeakLineDerivOn.indicator` and `TauCeti.HasWeakFDerivOn.indicator`: extending a
  function and its weak derivative by zero off `Ω` preserves the weak derivative on `Ω`.
* `TauCeti.hasWeakLineDerivOn_zero` and `TauCeti.hasWeakFDerivOn_zero`: the zero function has
  weak derivative `0`.
* `TauCeti.HasWeakLineDerivOn.add`, `.neg`, `.sub`, `.const_smul`, `.sum` and their
  `TauCeti.HasWeakFDerivOn` counterparts: linearity in the function.
* `TauCeti.HasWeakFDerivOn.prodMk`: the pair of two weakly differentiable maps is weakly
  differentiable, with the paired derivative.
* `TauCeti.HasWeakLineDerivOn.clm_comp` and `TauCeti.HasWeakFDerivOn.clm_comp`: a continuous
  linear map on the codomain passes through the weak derivative, which is how a vector-valued weak
  derivative is read off its scalar components.
* `TauCeti.HasWeakFDerivOn.compLp`: the same for `Lᵖ` classes, with `ContinuousLinearMap.compLp`.
* `TauCeti.HasWeakLineDerivOn.integral_inner_lineDeriv_eq_neg`: the defining identity tested
  against a test function valued in a finite-dimensional real inner product space,
  `∫ ⟪∂_v φ, u⟫ = -∫ ⟪φ, u'⟫`.
* `TauCeti.HasWeakLineDerivOn.add_direction`, `.smul_direction`, `.sum_direction` and
  `TauCeti.hasWeakLineDerivOn_zero_direction`: linearity in the direction, which is what makes
  the `TauCeti.HasWeakFDerivOn` packaging the right one.
* `Module.Basis.hasWeakFDerivOn_of_forall`: a candidate weak derivative need only be checked in
  the directions of a basis.
* `TauCeti.contDiffOn_sum_innerSL_and_hasWeakFDerivOn`: `Cᵏ` weak derivatives along an orthonormal
  basis assemble into a `Cᵏ` weak Fréchet derivative.
* `TauCeti.HasWeakLineDerivOn.hasWeakFDerivOn_toSpanSingleton` and
  `TauCeti.HasWeakLineDerivOn.hasWeakFDerivOn_toSpanSingletonLIE_compLp`: on `ℝ`, a weak line
  derivative in direction `1` lifts to a weak Fréchet derivative (and via `compLp` for an `Lᵖ`
  derivative).
* `TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt` and
  `TauCeti.hasWeakFDerivOn_of_differentiableOn`: for an additive Haar measure `μ` on a
  finite-dimensional `E` with its Borel σ-algebra and a complete `F`, a function with a classical
  derivative at every point of `Ω` whose classical derivative is locally integrable on `Ω` (for
  `TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt`, the function `u` as well) has it as a weak
  derivative.
* `ContDiffOn.hasWeakFDerivOn_fderiv`: for an additive Haar measure on a finite-dimensional `E`
  with its Borel σ-algebra and a complete `F`, a `C¹` function on `Ω` has its classical derivative
  as weak derivative.
* `TauCeti.hasWeakFDerivOn_of_forall_integral_fderiv_smul`: for a complete `F`, any `μ` and
  functions `u` and `U` that are locally integrable on the whole space, integration by parts on
  the whole space against every smooth function with compact support makes `U` a weak derivative
  of `u` on every open set, which is how a function with an integrable singularity, such as a
  fundamental solution, is shown to be weakly differentiable.
* `TauCeti.hasWeakLineDerivOn_const` and `TauCeti.hasWeakFDerivOn_const`: against an additive Haar
  measure on a finite-dimensional `E` with its Borel σ-algebra and for complete `F`, a constant
  has weak derivative `0`.
* `TauCeti.hasWeakFDerivOn_of_eqOn_continuousLinearMap`: under the same assumptions, a map that
  agrees on `Ω` with a continuous linear map `A` has the constant weak derivative `A`.
* `TauCeti.HasWeakFDerivOn.locallyIntegrableOn_gradient`: in finite dimension, a weak gradient is
  locally integrable on `Ω`.
* `TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn`: for an additive Haar measure on a
  finite-dimensional inner product space `E` with its Borel σ-algebra, a `C¹` function on `Ω` has
  weak derivative the linear functional represented by its gradient.
* `TauCeti.hasWeakFDerivOn_testFunction`: under the same assumptions, a test function has weak
  derivative the linear functional represented by its gradient.
* `TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient`: the gradient of a test
  function vanishes off its support, so pairings with it may be integrated over any set
  containing it.
* `TauCeti.HasWeakLineDerivOn.ae_eq` and `TauCeti.HasWeakFDerivOn.ae_eq`: for a
  finite-dimensional `E` with its Borel σ-algebra, uniqueness almost everywhere on `Ω`.
* `TauCeti.HasWeakLineDerivOn.ae_eq_zero_of_isOpen`: under the same assumptions, a weak line
  derivative vanishes almost everywhere on an open set where the function does.
* `TauCeti.HasWeakFDerivOn.ae_apply_eq_zero_of_notMem_tsupport`: in particular, a weak
  derivative vanishes almost everywhere on `Ω` off the support of the function, in each
  direction and, as `TauCeti.HasWeakFDerivOn.ae_eq_zero_of_notMem_tsupport`, as a linear map.
* `TauCeti.HasWeakLineDerivOn.ae_eq_lineDeriv` and `TauCeti.HasWeakFDerivOn.ae_eq_fderiv`: for an
  additive Haar measure on a finite-dimensional `E` with its Borel σ-algebra, where the classical
  derivative exists and is locally integrable on `Ω`, the weak one agrees with it almost
  everywhere.
-/

public section

namespace TauCeti

open _root_.MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {v : E}

/-! ### The definitions -/

section Defs

variable [MeasurableSpace E] {μ : Measure E} {u u' : E → F}

end Defs

/-! ### Integrability of the defining integrands -/

section Integrability

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {u u' : E → F}

/-- The direction-`v` derivative of a test function on `Ω` is again a test function on `Ω`, so it
too scales a function locally integrable on `Ω` to a globally integrable one. -/
theorem integrable_lineDeriv_smul_of_locallyIntegrableOn {w : E → F}
    (hw : LocallyIntegrableOn w Ω μ) (φ : 𝓓(Ω, ℝ)) (v : E) :
    Integrable (fun x => lineDeriv ℝ (φ : E → ℝ) x v • w x) μ := by
  simpa only [TestFunction.lineDerivCLM_apply_of_le le_top] using
    (TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)).integrable_smul hw

end Integrability

/-! ### Linearity -/

section Linearity

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}

end Linearity

/-! ### Testing against vector-valued test functions -/

section Inner

open scoped InnerProductSpace

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

end Inner

/-! ### Scaling the direction -/

section SmulDirection

variable [MeasurableSpace E] {μ : Measure E} {u u' : E → F}

end SmulDirection

/-! ### Assembling the directions of a basis -/

section Basis

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {u : E → F}

end Basis

/-! ### Classical derivatives are weak derivatives

This is where the measure is taken to be an additive Haar measure on a finite-dimensional `E` with
its Borel σ-algebra: Mathlib's integration by parts is available for such a `μ`, and it is what
makes the weak derivative of this section the classical one. Translation invariance is sufficient,
not necessary (see *The measure* in the module docstring). -/

section Classical

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u u' : E → F}

end Classical

/-! ### `C¹` functions and test functions are weakly differentiable

A function of class `C¹` on `Ω`, and in particular a test function, has its classical derivative
as a weak one. On an inner product space the derivative is recorded through its Riesz
representative, the gradient, which is the form in which the Sobolev spaces consume it. -/

section TestFunction

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

open scoped Gradient InnerProductSpace

end TestFunction

/-! ### Uniqueness -/

section Uniqueness

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} {u : E → F}

end Uniqueness

/-! ### The weak derivative of a classically differentiable function -/

section Comparison

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {u u' : E → F}

end Comparison

end TauCeti
