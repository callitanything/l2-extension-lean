/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Convolution/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Convolution existence and continuous linear maps

An essentially bounded function convolves with an integrable function at every point of a
measurable additive group with a measure invariant under left translations and negation
(`MeasureTheory.convolutionExists_of_ae_norm_le_of_integrable` and
`MeasureTheory.convolutionExists_of_integrable_of_ae_norm_le`). No topology on the group or
sigma-finiteness of the measure is required. For Hölder conjugate exponents `p` and `q`, the
convolution of `f ∈ Lᵖ` with `g ∈ L^q` is bounded. For two integrable fields and an
essentially bounded function, convolution along compatible bilinear maps is associative at every
point; this associativity statement requires only right-translation invariance and
s-finiteness.

A continuous linear map `L : F →L[𝕜] F'` between Banach spaces commutes with
convolution against a scalar kernel `ρ : G → 𝕜`: `ρ ⋆ (L ∘ f) = L (ρ ⋆ f)` at every point where
`ρ ⋆ f` exists (`ContinuousLinearMap.convolution_lsmul_comp_comm`). This is the convolution form
of `ContinuousLinearMap.integral_comp_comm`. It lets a mollification be moved through a continuous
linear map, for instance to mollify the image of a function in a dual space.

Mollification by a nonnegative real kernel `ρ` of integral `1` supported in `ball 0 R` preserves
one-sided bounds: a lower (upper) bound on `g` over `ball x₀ R` is a lower (upper) bound on
`(ρ ⋆ g) x₀`, and a bound on the norm of a vector-valued `f` over `ball x₀ R` bounds the norm of
`(ρ ⋆ f) x₀`. So as the supports of the kernels shrink, the mollifications of a function lower
(upper) semicontinuous at `x₀` eventually lie almost above (below) its value there, and the minimum
(maximum) of the mollification and the function tends to that value.

A convolution `(f ⋆ g) x` only sees `g` at the points `x - t` with `t` in the support of `f`, so
`g` may be replaced by its indicator on any set containing them. Consequently, pairing a
convolution `ρ ⋆ u` with a continuous compactly supported `ψ` only involves `u` on the compact set
`tsupport ψ - tsupport ρ`, and Fubini moves the kernel outside:
`∫ ψ (ρ ⋆ u) = ∫ ρ(t) (∫ ψ(x) u(x - t) dx) dt` for `u` locally integrable near that set.
Swapping the factors, a locally integrable `K` convolved with an integrable compactly supported
`g` pairs as `∫ ψ (K ⋆ g) = ∫ g(t) (∫ ψ(x) K(x - t) dx) dt`.

Convolving an essentially bounded `g` with an integrable kernel `K` gives a function bounded
everywhere by `‖K‖₁ ‖g‖_∞`, whose increments `(K ⋆ g) (x + h) - (K ⋆ g) x` are the convolutions of
`g` with the increments of the kernel, hence bounded by `‖K (· + h) - K‖₁ ‖g‖_∞`. For a smooth
kernel this makes `K ⋆ g` Lipschitz, with a constant controlled by the `L¹` norm of the
derivative of `K`.

If a measure-preserving map `φ` carries `f` to `f₀`, the convolution `(f ⋆ g) p` may be integrated
over the initial positions `x` instead of the current positions `φ x`:
`(f ⋆ g) p = ∫ L (f₀ x) (g (p - φ x)) dμ(x)`.

Against a kernel `f` of integral zero supported in `ball 0 R`, the constant `g x₀` convolves to
zero, so `(f ⋆ g) x₀` is bounded by `‖L‖ (∫ ‖f‖)` times the oscillation of `g` on `ball x₀ R`.

For a continuous compactly supported kernel `ψ` and a locally integrable `f`, writing
`f x - (ψ ⋆ f) x` and `(ψ ⋆ f) x - (ψ ⋆ f) y` as single integrals bounds them by `ψ`-weighted
integrals of increments of `f`; when `ψ` has integral `1`, is bounded by `M` and vanishes off
`closedBall 0 t`, the first is at most `M` times the integral of `‖f x - f w‖ₑ` over
`w ∈ closedBall x t`.

## Main declarations

* `MeasureTheory.convolutionExists_of_ae_norm_le_of_integrable`,
  `MeasureTheory.convolutionExists_of_integrable_of_ae_norm_le`: existence of `f ⋆ g` when one
  factor is integrable and the other essentially bounded.
* `MeasureTheory.isBounded_range_convolution_of_memLp`: the convolution of `f ∈ Lᵖ` with
  `g ∈ L^q`, for Hölder conjugate `p` and `q`, is bounded.
* `MeasureTheory.convolution_comp_neg_apply_zero`,
  `MeasureTheory.convolution_lsmul_comp_neg_apply_zero`: convolving with the reflection
  `t ↦ f (-t)` and evaluating at `0` gives the pairing `∫ L (f t) (g t)`, and `∫ f • g` for
  scalar `f`.
* `MeasureTheory.norm_convolution_le_integral_norm_mul_norm`,
  `MeasureTheory.norm_convolution_lsmul_le_integral_norm_mul_norm` and
  `MeasureTheory.norm_convolution_lsmul_add_sub_le`: the sup bound (along a bilinear map and
  along scalar multiplication) and the increment bound of the
  convolution of an `L^∞` function with an integrable kernel.
* `MeasureTheory.MeasurePreserving.convolution_eq_integral_comp`: if a measure-preserving map
  `φ` carries `f` to `f₀`, then `(f ⋆ g) p = ∫ L (f₀ x) (g (p - φ x)) dμ(x)`.
* `MeasureTheory.AEStronglyMeasurable.convolution_fst`: the convolution `(x, ω) ↦ (f ⋆ u(·, ω)) x`
  in the first variable of a function on a product is almost everywhere strongly measurable.
* `MeasureTheory.convolution_eq_zero_of_not_completeSpace`: without completeness of the target
  every convolution is the zero function.
* `MeasureTheory.ConvolutionExistsAt.distrib_sub`,
  `MeasureTheory.ConvolutionExists.distrib_sub`: `f ⋆ (g - g') = f ⋆ g - f ⋆ g'`.
* `MeasureTheory.convolution_comp_addEquiv`: `(f ∘ e) ⋆ (g ∘ e) = (f ⋆ g) ∘ e` for a
  measure-preserving additive equivalence `e`.
* `MeasureTheory.convolution_assoc_of_integrable_of_ae_norm_le`: pointwise associativity along
  compatible bilinear maps for two integrable fields and an essentially bounded function.
* `ContinuousLinearMap.convolution_lsmul_comp_comm`: `ρ ⋆ (L ∘ f) = L (ρ ⋆ f)`.
* `MeasureTheory.le_convolution_lsmul_of_forall_le` and
  `MeasureTheory.convolution_lsmul_le_of_forall_le`: one-sided bounds on a ball pass to the
  mollification at its centre.
* `MeasureTheory.norm_convolution_lsmul_le_of_forall_norm_le`: a norm bound on a ball passes to the
  mollification at its centre.
* `MeasureTheory.eventually_lt_convolution_lsmul_of_lowerSemicontinuousAt` and
  `MeasureTheory.eventually_convolution_lsmul_lt_of_upperSemicontinuousAt`: mollification by
  shrinking kernels at a point of lower (upper) semicontinuity.
* `MeasureTheory.tendsto_min_convolution_lsmul_of_lowerSemicontinuousAt` and
  `MeasureTheory.tendsto_max_convolution_lsmul_of_upperSemicontinuousAt`: the minimum (maximum) of
  the mollification and the function converges to the value at a point of lower (upper)
  semicontinuity.
* `MeasureTheory.convolution_indicator_eq_of_forall_sub_mem`: replacing `g` by its indicator on a
  set containing `x - support f` does not change `(f ⋆ g) x`.
* `MeasureTheory.indicator_convolution_eq_of_forall_sub_mem` and
  `MeasureTheory.convolutionExistsAt_indicator_iff_of_forall_sub_mem`: replacing `f` by its
  indicator on a set containing every `t` with `x - t ∈ support g` changes neither `(f ⋆ g) x` nor
  its existence.
* `MeasureTheory.integral_mul_convolution_eq_integral_mul_integral_comp_sub`: the Fubini identity
  `∫ ψ (ρ ⋆ u) = ∫ ρ(t) (∫ ψ(x) u(x - t) dx) dt` for compactly supported `ψ` and `ρ`.
* `MeasureTheory.integral_mul_convolution_eq_integral_mul_integral_left_comp_sub`: the same
  identity with the pairing moved onto a locally integrable kernel,
  `∫ ψ (K ⋆ g) = ∫ g(t) (∫ ψ(x) K(x - t) dx) dt`.
* `MeasureTheory.norm_convolution_le_of_integral_eq_zero`: convolution with a kernel of integral
  zero is bounded by the oscillation of the other factor.
* `MeasureTheory.enorm_sub_convolution_lsmul_le` and
  `MeasureTheory.enorm_sub_convolution_lsmul_le_mul_lintegral`: the distance from `f x` to
  `(ψ ⋆ f) x` is bounded by a `ψ`-weighted integral of the increments `‖f x - f w‖ₑ`.
* `MeasureTheory.enorm_convolution_lsmul_sub_convolution_lsmul_le`: the increments of `ψ ⋆ f` are
  bounded by a `ψ`-weighted integral of the increments of the translates of `f`.
-/

public section

open MeasureTheory
open scoped Convolution ENNReal

namespace MeasureTheory

variable {G E E' F : Type*} {f : G → E} {g : G → E'} {M : ℝ}

section NotCompleteSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F] [Sub G] [MeasurableSpace G] {μ : Measure G} {L : E →L[𝕜] E' →L[𝕜] F}

end NotCompleteSpace

section Sub

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F] [Sub G] [MeasurableSpace G] {μ : Measure G} {L : E →L[𝕜] E' →L[𝕜] F}
  {g' : G → E'}

end Sub

section AddEquiv

variable {𝕜 G' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F] [AddGroup G] [AddGroup G'] [MeasurableSpace G] [MeasurableSpace G']
  {μ : Measure G} {ν : Measure G'}

end AddEquiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [AddGroup G] [MeasurableSpace G]
  [MeasurableAdd G] [MeasurableNeg G] {μ : Measure G} [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  (L : E →L[𝕜] E' →L[𝕜] F)

section Assoc

variable {𝕜 G E E' E'' F F' F'' : Type*} [RCLike 𝕜]
  [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F'] [CompleteSpace F']
  [NormedAddCommGroup F''] [NormedSpace ℝ F''] [NormedSpace 𝕜 F''] [CompleteSpace F'']
  {f : G → E} {g : G → E'} {h : G → E''} {M : ℝ}

end Assoc

section Bounded

variable {𝕜 G F : Type*} [RCLike 𝕜] [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
  [MeasurableNeg G] {μ : Measure G} [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] {K : G → 𝕜}

end Bounded

section MeasurePreserving

variable {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedSpace 𝕜 F] [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
  (L : E →L[𝕜] E' →L[𝕜] F)

end MeasurePreserving

end MeasureTheory

namespace MeasureTheory

open ContinuousLinearMap Filter Metric Topology

section OneSided

variable {G : Type*} [SeminormedAddCommGroup G] [MeasurableSpace G] {μ : Measure G}
  {ρ g : G → ℝ} {x₀ : G} {R c : ℝ}

variable {ι : Type*} {l : Filter ι} {ρ : ι → G → ℝ}

end OneSided

section Support

variable {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedSpace ℝ F]

/-- A convolution at `x` sees `g` only at the points `x - t` with `t` in the support of the
kernel `f`, so `g` may be replaced by its indicator on any set containing all of them. -/
theorem convolution_indicator_eq_of_forall_sub_mem [Sub G] [MeasurableSpace G] {μ : Measure G}
    (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E} {g : G → E'} {s : Set G} {x : G}
    (h : ∀ t ∈ Function.support f, x - t ∈ s) :
    (f ⋆[L, μ] s.indicator g) x = (f ⋆[L, μ] g) x := by
  simp only [convolution_def]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : f t = 0
  · simp [ht]
  · simp only [Set.indicator_of_mem (h t ht)]

section Indicator

variable [Sub G] (L : E →L[𝕜] E' →L[𝕜] F) {K : G → E} {f : G → E'} {s : Set G} {x : G}

omit [NormedSpace ℝ F] in
/-- The integrand of a convolution at `x` sees the kernel `K` only at the points `t` with
`x - t` in the support of `f`, so `K` may be replaced by its indicator on any set containing all
of them. -/
private theorem indicator_convolution_integrand_eq (h : ∀ t, x - t ∈ Function.support f → t ∈ s) :
    (fun t ↦ L (s.indicator K t) (f (x - t))) = fun t ↦ L (K t) (f (x - t)) := by
  funext t
  by_cases ht : f (x - t) = 0
  · simp [ht]
  · rw [Set.indicator_of_mem (h t ht)]

variable [MeasurableSpace G] {μ : Measure G}

/-- A convolution at `x` sees the kernel `K` only at the points `t` with `x - t` in the support of
`f`, so `K` may be replaced by its indicator on any set containing all of them. -/
theorem indicator_convolution_eq_of_forall_sub_mem
    (h : ∀ t, x - t ∈ Function.support f → t ∈ s) :
    (s.indicator K ⋆[L, μ] f) x = (K ⋆[L, μ] f) x := by
  simp only [convolution_def, indicator_convolution_integrand_eq L h]

end Indicator

end Support

section Fubini

variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] {μ : Measure G}

/-- **Pairing a convolution with a test function.** For a continuous compactly supported `ψ`, an
integrable compactly supported kernel `ρ` and a function `u` locally integrable on a set `s`
containing `tsupport ψ - tsupport ρ`, Fubini gives
`∫ ψ (ρ ⋆ u) = ∫ ρ(t) (∫ ψ(x) u(x - t) dx) dt`. -/
theorem integral_mul_convolution_eq_integral_mul_integral_comp_sub [SFinite μ]
    [μ.IsAddRightInvariant] {ψ ρ u : G → ℝ} {s : Set G} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hρ : Integrable ρ μ) (hρc : HasCompactSupport ρ)
    (hu : LocallyIntegrableOn u s μ) (hs : ∀ t ∈ tsupport ρ, ∀ x ∈ tsupport ψ, x - t ∈ s) :
    ∫ x, ψ x * (ρ ⋆[lsmul ℝ ℝ, μ] u) x ∂μ = ∫ t, ρ t * ∫ x, ψ x * u (x - t) ∂μ ∂μ := by
  -- Only the values of `u` on the compact set `K = tsupport ψ - tsupport ρ ⊆ s` enter either
  -- side, and `u` is integrable there.
  set K := (fun p : G × G ↦ p.1 - p.2) '' (tsupport ψ ×ˢ tsupport ρ)
  have hK : IsCompact K := (hψc.isCompact.prod hρc.isCompact).image (by fun_prop)
  have hKs : K ⊆ s := by
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact hs t ht x hx
  have hmem {x t : G} (hx : ψ x ≠ 0) (ht : ρ t ≠ 0) : x - t ∈ K :=
    Set.mem_image_of_mem _ (Set.mk_mem_prod (subset_tsupport _ hx) (subset_tsupport _ ht))
  have hw : Integrable (K.indicator u) μ :=
    (hu.integrableOn_compact_subset hKs hK).integrable_indicator hK.measurableSet
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hψc
  have hint : Integrable (fun p : G × G ↦ ψ p.1 * (ρ p.2 * K.indicator u (p.1 - p.2)))
      (μ.prod μ) :=
    (hρ.convolution_integrand (lsmul ℝ ℝ) hw).bdd_mul
      (hψ.comp continuous_fst).aestronglyMeasurable (.of_forall fun p ↦ hC p.1)
  calc ∫ x, ψ x * (ρ ⋆[lsmul ℝ ℝ, μ] u) x ∂μ
      = ∫ x, ∫ t, ψ x * (ρ t * K.indicator u (x - t)) ∂μ ∂μ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        by_cases hx : ψ x = 0
        · simp [hx]
        rw [← convolution_indicator_eq_of_forall_sub_mem _ fun t ht ↦ hmem hx ht]
        simp only [convolution_lsmul, smul_eq_mul, ← integral_const_mul]
    _ = ∫ t, ∫ x, ψ x * (ρ t * K.indicator u (x - t)) ∂μ ∂μ := integral_integral_swap hint
    _ = ∫ t, ρ t * ∫ x, ψ x * u (x - t) ∂μ ∂μ := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        by_cases hx : ψ x = 0
        · simp [hx]
        by_cases ht : ρ t = 0
        · simp [ht]
        rw [Set.indicator_of_mem (hmem hx ht), mul_left_comm]

/-- **Pairing a convolution with a test function, kernel inside.** For a continuous compactly
supported `ψ`, a locally integrable `K` and an integrable compactly supported `g`, Fubini gives
`∫ ψ (K ⋆ g) = ∫ g(t) (∫ ψ(x) K(x - t) dx) dt`, so the pairing moves onto the locally integrable
factor `K`. -/
theorem integral_mul_convolution_eq_integral_mul_integral_left_comp_sub [SFinite μ]
    [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant] [μ.IsNegInvariant] {ψ K g : G → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hK : LocallyIntegrable K μ)
    (hg : Integrable g μ) (hgc : HasCompactSupport g) :
    ∫ x, ψ x * (K ⋆[lsmul ℝ ℝ, μ] g) x ∂μ = ∫ t, g t * ∫ x, ψ x * K (x - t) ∂μ ∂μ := by
  rw [convolution_symm (lsmul ℝ ℝ) (by ext; simp)]
  exact integral_mul_convolution_eq_integral_mul_integral_comp_sub hψ hψc hg hgc
    (hK.locallyIntegrableOn Set.univ) fun _ _ _ _ ↦ Set.mem_univ _

end Fubini

section ZeroIntegral

variable {𝕜 G E E' F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [SeminormedAddCommGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {μ : Measure G}
  [μ.IsAddLeftInvariant] [SFinite μ]

end ZeroIntegral

section Increments

variable {G F : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [μ.IsAddLeftInvariant] [μ.IsNegInvariant] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ψ : G → ℝ} {f : G → F}

end Increments

section Reflection

variable {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜] [AddGroup G] [MeasurableSpace G]
  [MeasurableNeg G] {μ : Measure G} [μ.IsNegInvariant] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F]

end Reflection

section Prod

variable {𝕜 G Ω E E' F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedSpace ℝ F] [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] [MeasurableSpace Ω] {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
  {P : Measure Ω} [SFinite P]

end Prod

end MeasureTheory
