/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/TestFunction/Translation.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Translation of test functions

This file translates a test function on an open set `V` in the opposite direction to a vector
`h`, producing a test function on any open set `Ω` that contains `V + h`. The codomain may be
any real normed space. This is the common test-function operation used to prove translation
invariance of weak derivatives and distributional variation.

## Main declarations

* `TauCeti.translateTestFunction`: translate a test function while changing its domain.
* `TauCeti.translateTestFunction_apply`: evaluation of a translated test function.
* `TauCeti.fderiv_translateTestFunction`: Fréchet derivatives commute with translation.
* `TauCeti.lineDeriv_translateTestFunction`: directional derivatives commute with translation.
* `TauCeti.gradient_translateTestFunction`, `TauCeti.fderiv_gradient_translateTestFunction`: the
  gradient and its derivative, the Hessian, commute with translation.
* `TauCeti.exists_testFunction_eq_intervalIntegral`: segment averages of a test function are test
  functions.
* `TauCeti.reflectTranslateTestFunction`: the reflected translate `t ↦ ρ (y - t)` of a smooth
  compactly supported function, as a test function on `Omega`.
* `TauCeti.fderiv_reflectTranslateTestFunction`, `TauCeti.lineDeriv_reflectTranslateTestFunction`:
  derivatives of the reflected translate.
-/

public section

noncomputable section

namespace TauCeti

open Function MeasureTheory Set TestFunction TopologicalSpace
open scoped ContDiff
open scoped Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Omega V : Opens E} {h : E}

/-- The reflected translate `t ↦ ρ (y - t)` of a smooth compactly supported function `ρ`, as a
test function on `Omega`; this needs `y - t ∈ Omega` for every `t` in the support of `ρ`. Its
pairing with a function `u` is the convolution `(ρ ⋆ u) y`. -/
def reflectTranslateTestFunction (ρ : E → F) (y : E)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hy : ∀ t ∈ tsupport ρ, y - t ∈ Omega) :
    𝓓(Omega, F) :=
  ⟨ρ ∘ Homeomorph.subLeft y, hρ.comp (contDiff_const.sub contDiff_id),
    hρc.comp_homeomorph _, fun t ht ↦ by
      simpa using hy _ (tsupport_comp_subset_preimage ρ (Homeomorph.subLeft y).continuous ht)⟩

/-- The reflected translate of `ρ` about `y` takes the value `ρ (y - t)` at `t`. -/
@[simp]
theorem reflectTranslateTestFunction_apply (ρ : E → F) (y : E)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hy : ∀ t ∈ tsupport ρ, y - t ∈ Omega)
    (t : E) : reflectTranslateTestFunction ρ y hρ hρc hy t = ρ (y - t) :=
  (rfl)

end TauCeti

namespace TauCeti

open Set TopologicalSpace
open scoped Distributions Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Omega V : Opens E} {h : E}

end TauCeti
