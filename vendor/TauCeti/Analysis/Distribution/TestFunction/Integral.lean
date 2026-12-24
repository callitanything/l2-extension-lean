/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/TestFunction/Integral.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Geometry.Manifold.Measure.PeakFunction
public import Mathlib.Analysis.RCLike.ContinuousMap

/-!
# Integrals of test functions against measures

Let `Ω` be an open set of a real normed space `E`. A test function `φ ∈ 𝓓^{n}(Ω, F)` restricts to
a compactly supported continuous function on the subspace `Ω`, with topological support
`((↑) : Ω → E) ⁻¹' tsupport φ`. Let `ν` be a measure on `Ω`. If `K ⊆ E` contains the ordinary
support of `φ` and its preimage `K' = ((↑) : Ω → E) ⁻¹' K` has finite measure, then
`‖∫ φ dν‖ ≤ ν(K') ‖φ‖_∞`.

The integrability, normalization, positivity and determination results assume that open sets
in `E` are measurable. Under this assumption, integration against a measure finite on compact
sets gives a distribution of order zero by the estimate above. A test function pairs integrably
with any locally integrable function on `Ω` through a continuous bilinear or sesquilinear map.

In finite dimensions every nonempty open subset of the domain contains a nonnegative integral-one
test for any measure finite on compact sets and positive on nonempty open sets. We use the smooth
peak from `TauCeti.exists_contMDiff_nonneg_tsupport_subset_integral_eq_one`. These tests
recover the coefficient of a constant distribution on arbitrarily small neighborhoods. For such
a measure, every nonzero test function has positive squared-norm integral over `Ω`.

Against a left-invariant Borel measure, the directional derivative of a `C^n` test function
(`1 ≤ n`) has integral zero. A nonzero integral would force the measure to be Haar, so Mathlib's
integration by parts against the constant function `1` applies.

On a finite-dimensional space, against a measure finite on compact sets and positive on nonempty
open sets, a continuous Banach-valued function on an open set is determined there by its integrals
against smooth compactly supported functions, by Mathlib's fundamental lemma of the calculus of
variations. These integrals determine Banach-valued test functions on any real normed space.

## Main definitions

* `TestFunction.toCompactlySupportedContinuousMap`: the restriction of a test function on `Ω` to a
  compactly supported continuous function on the subspace `Ω`.

## Main results

* `TestFunction.tsupport_toCompactlySupportedContinuousMap`: the topological support of this
  restriction is `((↑) : Ω → E) ⁻¹' tsupport φ`.
* `TestFunction.coe_extendZero_toCompactlySupportedContinuousMap`: extending this restriction by
  zero (`CompactlySupportedContinuousMap.extendZero`) recovers the test function.
* `TestFunction.norm_integral_le_measureReal_mul_norm`: the sup-norm estimate above.
* `TestFunction.integrable_subtype`: a test function on `Ω` is integrable against every measure
  on `Ω` that is finite on compact sets.
* `TestFunction.integrable_bilin_subtype`: `x ↦ B (φ x) (g x)` is integrable for `g` locally
  integrable for a measure on `Ω` and a continuous bilinear or sesquilinear map `B`.
* `TestFunction.integral_smul_congr_of_eqOn`: `∫ φ • g₁ ∂μ = ∫ φ • g₂ ∂μ` whenever `g₁ = g₂` on `Ω`.
* `TestFunction.integralAgainstBilinCLM_congr_ae`: Mathlib's pairing
  `TestFunction.integralAgainstBilinCLM B μ g` only depends on `g` almost everywhere on `Ω`.
* `TestFunction.integrable_smul_of_continuousOn`: `x ↦ φ x • f x` is integrable for `f` continuous
  on a set containing the topological support of `φ`.
* `TestFunction.integrable_inner_subtype`: the pairing `⟪φ x, v x⟫_𝕜` of a test vector field with
  a locally integrable field is integrable.
* `TestFunction.enorm_integral_inner_le_withDensity`: the pairing of a test field supported in `U`
  and bounded by `1` with `v` is at most the mass of `|v| m` on `U`.
* `TestFunction.exists_nonneg_integral_eq_one`: a nonnegative integral-one test supported in any
  nonempty open subset of the domain.
* `TestFunction.exists_integral_eq`: every vector of a Banach space is the integral of such a
  test function.
* `TestFunction.setIntegral_norm_sq_pos`: `0 < ∫_Ω ‖φ‖²` for a nonzero test function `φ`.
* `TestFunction.integral_lineDeriv_eq_zero`: `∫ ∂_w φ dμ = 0` for any `C^n` test function with
  `1 ≤ n` and any left-invariant Borel measure `μ`.
* `IsOpen.eqOn_zero_of_integral_contDiff_smul_eq_zero`: a continuous Banach-valued function on
  an open set `U` vanishes there if its integrals against smooth tests supported in `U` vanish.
* `TestFunction.ext_of_forall_integral_smul_eq`: a Banach-valued test function is determined by
  its integrals against smooth compactly supported functions.
-/

public section

open MeasureTheory TopologicalSpace
open scoped Distributions BoundedContinuousFunction CompactlySupported InnerProductSpace ENNReal

namespace TestFunction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

section ToCompactlySupported

end ToCompactlySupported

variable [MeasurableSpace E]

section CongrAE

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Algebra ℝ 𝕜] [NormedSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] {F₂ F₃ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃] [NormedSpace ℝ F₃] [IsScalarTower ℝ 𝕜 F₃]

end CongrAE

section InnerPairing

variable {𝕜 G : Type*} [RCLike 𝕜] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [NormedSpace ℝ G]

end InnerPairing

section IntegralOne

open scoped Manifold

variable [FiniteDimensional ℝ E] [OpensMeasurableSpace E] {μ : Measure E}
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- There is a nonnegative integral-one test supported in any nonempty open subset of the
domain. The measure need not be translation invariant. -/
theorem exists_nonneg_integral_eq_one {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (hUΩ : U ⊆ Ω) :
    ∃ φ : 𝓓^{n}(Ω, ℝ), tsupport φ ⊆ U ∧ (∀ x, 0 ≤ φ x) ∧ ∫ x, φ x ∂μ = 1 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨f, hf, hfc, hf0, hfs, hint⟩ :=
    TauCeti.exists_contMDiff_nonneg_tsupport_subset_integral_eq_one 𝓘(ℝ, E) μ (hU.mem_nhds hx)
  exact ⟨⟨f, hf.contDiff.of_le (by simp), hfc, hfs.trans hUΩ⟩, hfs, hf0, hint⟩

end IntegralOne

section Positivity

variable [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  [μ.IsOpenPosMeasure]

end Positivity

section LineDeriv

variable [BorelSpace E] {μ : Measure E} [μ.IsAddLeftInvariant]

end LineDeriv

section Determination

open Set
open scoped ContDiff

variable [OpensMeasurableSpace E] [CompleteSpace F] {μ : Measure E}
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

end Determination

end TestFunction
