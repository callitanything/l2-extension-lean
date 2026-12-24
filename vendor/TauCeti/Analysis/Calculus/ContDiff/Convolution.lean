/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/ContDiff/Convolution.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Group.Integral
public import TauCeti.Analysis.Convolution.Basic

import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.MeasureTheory.Function.Holder

/-!
# Smoothness of convolutions with dominated kernels

Mathlib differentiates a convolution `f ⋆ g` under the integral sign when one factor is `C^n`
with compact support (`HasCompactSupport.contDiff_convolution_right`). Kernels such as the heat
kernel are not compactly supported, but their derivatives decay fast enough to be dominated,
uniformly over unit translates, by integrable functions: for each order `n` there is an
integrable `φ` with `‖D^n g (z + h)‖ ≤ φ z` whenever `‖h‖ ≤ 1`. This file proves that if the
other factor is essentially bounded, then `f ⋆ g` is as smooth as `g`, and its derivatives are
computed by differentiating `g` under the integral. The first-order argument is that of Mathlib's
`HasCompactSupport.hasFDerivAt_convolution_right`, with the compact-support bound replaced by the
domination hypothesis.

The dominated results use a measure invariant under translations and negation. Translations,
negation and open sets are measurable. The continuity theorem needs a seminormed abelian
domain, any nontrivially normed scalar field, and second-countability of either the domain or
the kernel's codomain. The convolution codomain also carries the real normed-space structure
needed for the Bochner integral. The dominated derivative statements use a second-countable
real normed domain.

The iterated derivative of `f ⋆[L, μ] g` is a convolution against the iterated derivative of `g`,
for the bilinear map `L_n` sending `(a, B)` to the multilinear map `m ↦ L a (B m)`
(`ContinuousLinearMap.compContinuousMultilinearMapL` composed with `L`).

For an integrable left kernel `f` with compact support, the right factor `g` can be differentiated
under the integral whenever open sets are measurable. At each point, continuity bounds the
derivatives of `g` on a neighbourhood of the translated support of `f`.

For a compactly supported `C^N` factor,
`HasCompactSupport.iteratedFDeriv_convolution_right` computes the `n`-th derivative for `n ≤ N`
on that factor, without a domination assumption, and
`HasCompactSupport.iteratedFDeriv_convolution_left` does the same with the factors swapped.
Applied to directions `v`, this is the convolution with the iterated directional derivative `∂^v`
of that factor. When the other factor is integrable and the compactly supported factor is `C¹`,
the `L¹`–`L∞` pairing bounds the derivative of the convolution by `‖L‖ * (∫ ‖f‖) * ⨆ ‖D g‖` (or
symmetrically with the factors swapped), making the convolution globally Lipschitz without any
boundedness assumption on the integrable factor or local finiteness of the measure.

For a compactly supported `C¹` factor `g`, the file also records the directional form
`∂ᵥ (f ⋆ g) = f ⋆ ∂ᵥ g` of Mathlib's rule `HasCompactSupport.hasFDerivAt_convolution_right`, in
which the derivative is a convolution with values in `F` rather than in a space of linear maps, and
its counterpart `∂ᵥ (f ⋆ g) = ∂ᵥ f ⋆ g` for a compactly supported `C¹` kernel `f`.

For mollification by a nonnegative compactly supported kernel `ρ` of integral `1`, the file
records two bounds that need no regularity of the mollified function `u`. One-sided bounds on the
forward differences of `u` in a direction pass to the directional derivative of `ρ ⋆ u`: this is
how a nonsmooth subsolution of a Hamilton–Jacobi inequality, such as a Hopf–Lax function, becomes
a smooth one. And a bounded `u` has a mollification with bounded derivatives of every order the
kernel allows, hence Lipschitz.

## Main declarations

* `MeasureTheory.continuous_convolution_right_of_dominated`: continuity of `f ⋆ g`.
* `MeasureTheory.hasFDerivAt_convolution_right_of_dominated`: `D (f ⋆ g) = f ⋆ D g`.
* `MeasureTheory.iteratedFDeriv_convolution_right_of_dominated`: `D^n (f ⋆ g) = f ⋆ D^n g`.
* `MeasureTheory.contDiff_convolution_right_of_dominated`,
  `MeasureTheory.contDiff_convolution_left_of_dominated`: `f ⋆ g` is `C^N` when the smooth factor
  is.
* `MeasureTheory.iteratedFDeriv_convolution_left_of_dominated`: `D^n (f ⋆ g) = D^n f ⋆ g`.
* `HasCompactSupport.hasFDerivAt_convolution_right_of_integrable`,
  `HasCompactSupport.iteratedFDeriv_convolution_right_of_integrable`: derivatives on the right
  for an integrable, compactly supported left kernel.
* `HasCompactSupport.iteratedFDeriv_convolution_right`,
  `HasCompactSupport.iteratedFDeriv_convolution_left`: `D^n (f ⋆ g) = f ⋆ D^n g` for compactly
  supported `C^N` `g`, respectively `D^n (f ⋆ g) = D^n f ⋆ g` for compactly supported `C^N` `f`,
  and `n ≤ N`.
* `HasCompactSupport.norm_fderiv_convolution_right_le_of_integrable`,
  `HasCompactSupport.norm_fderiv_convolution_left_le_of_integrable`: derivative norm bound for the
  convolution of an integrable function and a compactly supported `C¹` factor.
* `HasCompactSupport.lipschitzWith_convolution_right_of_integrable`,
  `HasCompactSupport.lipschitzWith_convolution_left_of_integrable`: corresponding global Lipschitz
  bounds.
* `HasCompactSupport.fderiv_convolution_right_apply`: for `g` compactly supported, the
  directional derivative `∂ᵥ (f ⋆ g) = f ⋆ ∂ᵥ g`.
* `HasCompactSupport.fderiv_convolution_left_apply`: for `f` compactly supported, the
  directional derivative falls on the kernel, `∂ᵥ (f ⋆ g) = ∂ᵥ f ⋆ g`.
* `HasCompactSupport.iteratedFDeriv_convolution_right_apply`,
  `HasCompactSupport.iteratedFDeriv_convolution_left_apply`: the iterated directional derivatives
  `∂^v (f ⋆ g)` are `f ⋆ ∂^v g`, respectively `∂^v f ⋆ g`, on the compactly supported factor.
* `HasCompactSupport.fderiv_fderiv_convolution_right_apply`: the same for two directional
  derivatives, `∂ᵥ ∂ᵥ' (f ⋆ g) = f ⋆ ∂ᵥ ∂ᵥ' g`.
* `HasCompactSupport.fderiv_convolution_left_apply_le`: mollifying by a nonnegative kernel of
  integral `1` turns a one-sided bound `u (y + s • d) ≤ u y + s * c` on forward differences into
  the bound `∂_d (ρ ⋆ u) ≤ c` on the directional derivative.
* `HasCompactSupport.norm_fderiv_convolution_left_le`: the mollification of a function bounded by
  `M` has derivative bounded by `M * ∫ ‖Dρ‖`.
* `HasCompactSupport.norm_iteratedFDeriv_convolution_left_le`: its `n`-th derivative is bounded by
  `M * ∫ ‖Dⁿρ‖`.
* `HasCompactSupport.lipschitzWith_convolution_left`: so it is Lipschitz with constant
  `M * ∫ ‖Dρ‖`.
-/

public section

noncomputable section

namespace MeasureTheory

open ContinuousLinearMap Filter Metric Set
open scoped Convolution Topology

variable {G E E' F : Type*} {f : G → E} {g : G → E'} {φ : G → ℝ} {M : ℝ}

section

variable [SeminormedAddCommGroup G] [SeminormedAddGroup E]
  [SeminormedAddGroup E'] [Norm F] (L : E → E' → F)

end

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [MeasurableSpace G] {μ : Measure G}
  [SeminormedAddCommGroup G] [OpensMeasurableSpace G] [MeasurableAdd G] [MeasurableNeg G]
  [SecondCountableTopologyEither G E'] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  (L : E →L[𝕜] E' →L[𝕜] F)

end

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F] [MeasurableSpace G] {μ : Measure G} {N : ℕ∞} (L : E →L[𝕜] E' →L[𝕜] F)

section

variable [NormedAddCommGroup G] [NormedSpace 𝕜 G] [OpensMeasurableSpace G]

end

variable [NormedAddCommGroup G] [NormedSpace 𝕜 G] [BorelSpace G] [SFinite μ]
  [μ.IsAddLeftInvariant]

end RCLike

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace G] {μ : Measure G} {N : ℕ∞} (L : E →L[ℝ] E' →L[ℝ] F)

section

variable [NormedAddCommGroup G] [NormedSpace ℝ G] [OpensMeasurableSpace G] [MeasurableAdd G]
  [MeasurableNeg G] [SecondCountableTopology G] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

end

variable [NormedAddCommGroup G] [NormedSpace ℝ G] [BorelSpace G] [SFinite μ]
  [μ.IsAddLeftInvariant]

/-- **Directional derivatives of a convolution.** If `f` is locally integrable and `g` is `C¹`
with compact support, then the derivative of `f ⋆ g` in a direction `v` is the convolution of `f`
with the derivative of `g` in the direction `v`. -/
theorem _root_.HasCompactSupport.fderiv_convolution_right_apply (hcg : HasCompactSupport g)
    (hf : LocallyIntegrable f μ) (hg : ContDiff ℝ 1 g) (x v : G) :
    fderiv ℝ (f ⋆[L, μ] g) x v = (f ⋆[L, μ] fun y => fderiv ℝ g y v) x := by
  rw [(hcg.hasFDerivAt_convolution_right L hf hg x).fderiv,
    convolution_precompR_apply L hf (hcg.fderiv (𝕜 := ℝ)) (hg.continuous_fderiv one_ne_zero) x v]

/-- **Iterated directional derivatives of a convolution fall on the compactly supported
factor.** If `f` is locally integrable and `g` is `C²` with compact support, then the derivative
in the direction `v` of the derivative of `f ⋆ g` in the direction `w` is the convolution of `f`
with the corresponding second derivative of `g`. -/
theorem _root_.HasCompactSupport.fderiv_fderiv_convolution_right_apply (hcg : HasCompactSupport g)
    (hf : LocallyIntegrable f μ) (hg : ContDiff ℝ 2 g) (x v w : G) :
    fderiv ℝ (fun y => fderiv ℝ (f ⋆[L, μ] g) y w) x v =
      (f ⋆[L, μ] fun y => fderiv ℝ (fun z => fderiv ℝ g z w) y v) x := by
  have hfw : ContDiff ℝ 1 fun y => fderiv ℝ g y w :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hcw : HasCompactSupport fun y => fderiv ℝ g y w :=
    (hcg.fderiv (𝕜 := ℝ)).comp_left (g := fun A : G →L[ℝ] E' => A w) (zero_apply w)
  have h₁ : (fun y => fderiv ℝ (f ⋆[L, μ] g) y w) = f ⋆[L, μ] fun y => fderiv ℝ g y w :=
    funext fun y => hcg.fderiv_convolution_right_apply L hf (hg.of_le (by norm_num)) y w
  rw [h₁, hcw.fderiv_convolution_right_apply L hf hfw x v]

section Mollifier

variable [μ.IsNegInvariant] {ρ : G → ℝ}

end Mollifier

end MeasureTheory
