/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/TestFunction/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.TestFunction
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
# Basic facts about test functions

A test function on `Ω` supported in an open set `Ω' ≤ Ω` is the extension by zero
(`TestFunction.monoCLM`) of a test function on `Ω'`. A test function on `Ω` times a function that
is `C^n` on `Ω`, with no condition off `Ω`, is again a test function on `Ω`.

Let `F` be a space with a finite basis `(bᵢ)` over a complete normed field `𝕜` that is a normed
`ℝ`-algebra acting compatibly on `F`, such as `ℝ` or `ℂ`. An `F`-valued test function `φ` has the
`𝕜`-valued components `bᵢ* ∘ φ`, obtained by postcomposition with the coordinate functionals of
the basis, and is recovered from them as
`φ = ∑ᵢ (bᵢ* ∘ φ) • bᵢ`. Conversely, for a `𝕜`-valued test function `ψ` and a vector `v : F`, any
continuous `𝕜`-linear functional `f` on `F` sends the test function `ψ • v` to the multiple
`f v • ψ`; in particular the components of `ψ • v` are the multiples `b.repr v i • ψ`. These
identities reduce statements about `F`-valued test functions to statements about scalar-valued
ones. Pointwise complex conjugation,
postcomposition with `Complex.conjCLE`, is an involution on complex test functions. On an
infinite-dimensional space every test function is zero (Riesz).

For an open partial homeomorphism `e : M → E`, such as a chart of a manifold, a test function `φ`
on the target of `e` has a compact support `e⁻¹(supp φ)` in `M`, which bounds the support of every
function on `M` vanishing off the source of `e` and wherever `φ ∘ e` vanishes.

## Main declarations

* `TestFunction.monoCLM_eq_id`: extension by zero from `Ω` to itself is the identity.
* `TestFunction.coe_monoCLM_of_le`: the inclusion `monoCLM` to a lower regularity and a larger
  open set does not change the underlying function.
* `TestFunction.congrCLE`: test functions on equal open sets, identified by `monoCLM` in both
  directions.
* `TestFunction.exists_monoCLM_eq_of_tsupport_subset`: a test function supported in a smaller
  open set is the extension by zero of a test function on that set.
* `TestFunction.exists_coe_eq_of_tsupport_subset`: a function `C^n` on `Ω` and supported in the
  support of a test function on `Ω` is a test function on `Ω`.
* `TestFunction.exists_coe_eq_smul_of_contDiffOn`: the product of a `C^n` test function on `Ω`
  with a function `C^n` on `Ω` is a `C^n` test function on `Ω`.
* `TestFunction.tsupport_subset_inter_of_apply_eq_smul`: a test function with values `g x • φ x`
  is supported in the supports of `g` and of `φ`.
* `TestFunction.sdiff_tsupport_nonempty_of_not_isCompact`: on a noncompact domain `Ω`, a test
  function vanishes on the nonempty set `Ω ∖ tsupport φ`.
* `TestFunction.eq_zero_of_not_finiteDimensional`: on an infinite-dimensional space every test
  function is zero.
* `TestFunction.postcompCLM_postcompCLM`: postcomposing with `L₁` and then with `L₂` is
  postcomposing with `L₂ ∘L L₁`.
* `TestFunction.postcompCLM_conj_postcompCLM_conj`: conjugating a complex test function twice
  gives it back.
* `TestFunction.sum_postcompCLM_toSpanSingleton_coord`: an `F`-valued test function is the sum
  of its components in a basis, times the basis vectors.
* `TestFunction.postcompCLM_postcompCLM_toSpanSingleton`: a continuous linear functional applied
  to `ψ • v`.
* `OpenPartialHomeomorph.isCompact_symm_image_tsupport`: the image `e⁻¹(supp φ)` of the support of
  a test function on the target of `e` is compact.
* `OpenPartialHomeomorph.symm_image_tsupport_subset_source`: the image `e⁻¹(supp φ)` lies in the
  source of `e`.
* `OpenPartialHomeomorph.hasCompactSupport_and_tsupport_subset_source_of_subset`: a function on
  `M` supported in `e⁻¹(supp φ)` has compact support inside the source of `e`.
* `OpenPartialHomeomorph.tsupport_subset_symm_image_tsupport`: a function on `M` vanishing off the
  source of `e` and wherever `φ ∘ e` vanishes is supported in `e⁻¹(supp φ)`.
* `TestFunction.compOfIsProperMap`: the composite of a `C^n` test function on `Ω` with a proper
  map that is `C^n` on the preimage of `Ω`, with its values, support bound, behaviour under
  identity and composition, and linearity.
* `TestFunction.compOfIsClosedEmbedding`: the pullback of a `C^n` test function on `Ω` along a
  closed embedding `f` that is `C^n` on `f ⁻¹' Ω`, the case of `TestFunction.compOfIsProperMap`
  with target `f ⁻¹' Ω`, with its support bound and linearity, and
  `TestFunction.lineTestFunction`: its restriction `t ↦ ψ (y + t • e)` to an affine line, the
  pullback along the closed embedding `TauCeti.isClosedEmbedding_add_smul_left`.
-/

public section

namespace TestFunction

open TopologicalSpace ContinuousLinearMap Topology
open scoped Distributions BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}

/-- On an infinite-dimensional space every test function is zero: a nonzero continuous function
with compact support forces finite dimension (Riesz,
`HasCompactSupport.eq_zero_or_finiteDimensional`). -/
theorem eq_zero_of_not_finiteDimensional (φ : 𝓓^{n}(Ω, F)) (hE : ¬FiniteDimensional ℝ E) :
    φ = 0 :=
  DFunLike.coe_injective <|
    (φ.hasCompactSupport.eq_zero_or_finiteDimensional ℝ φ.continuous).resolve_right hE

end TestFunction

namespace OpenPartialHomeomorph

open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}
  {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M E)

end OpenPartialHomeomorph
