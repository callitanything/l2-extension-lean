/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/LineDeriv/IntegrationByParts.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.SecondDerivative
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Integration by parts for directional derivatives

## Bilinear pairings of two directional derivatives of a compactly supported map

For a compactly supported `C²` map `u` on a finite-dimensional real space and a continuous
bilinear map `B`, the integral of `B (∂_v u) (∂_w u)` against a Haar measure does not change when
the two directions are exchanged. Integrating by parts in the direction `w` turns it into
`-∫ B (∂_w ∂_v u) u`, and the exchanged integral into `-∫ B (∂_v ∂_w u) u`; the two agree because
the second derivative is symmetric.

Consequently the integral vanishes whenever `B` is alternating. That is the vanishing of the
integral over the whole space of the pullback of a constant two-form along a compactly supported
map — the "null Lagrangian" phenomenon: for a map from the plane to the plane, with `B` the
standard area form and the two coordinate directions, the integrand is the Jacobian determinant.
It is what makes the energy of a compactly supported map into a symplectic vector space equal the
square of the `L²` norm of its Cauchy--Riemann defect.

## The uncertainty inequality

For a symmetric positive semidefinite bilinear form `B`, a linear functional `ℓ` and a direction
`v` with `ℓ v = 1`, every compactly supported `C¹` map `u` satisfies
`|ω| ∫ B(u, u) ≤ ∫ B(∂_v u, ∂_v u) + ω² ∫ ℓ² B(u, u)`. It comes from expanding
`0 ≤ ∫ B(∂_v u + ω ℓ u, ∂_v u + ω ℓ u)` and integrating the cross term by parts. For a function on
the line this is the lower bound `|ω|` for the harmonic oscillator `-d²/dx² + ω² x²`.

## Integration by parts against a Lipschitz function

For an open set `U`, a function `f` that is `C¹` on `U`, and a Lipschitz function `g` with
compact support in `U`, the identity `∫ (∂_v g) f = -∫ g (∂_v f)` holds, with `∂_v g` the
directional derivative of `g`, which exists almost everywhere by Rademacher's theorem. A cutoff
equal to one near the support of `g` reduces it to Mathlib's integration by parts for two
Lipschitz functions. This is the smooth case of integration by parts in `W^{1,p}` against a
Lipschitz test function.

## Main results

* `TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport`: integration by parts
  `∫ B f (∂_v g) = -∫ B (∂_v f) g` against a compactly supported `C¹` map `g`, for `f` that is
  `C¹` near the support of `g`.
* `TauCeti.integral_bilinear_fderiv_apply_eq_neg_integral_fderiv_fderiv_apply`: integration by
  parts `∫ B (∂_v f) (∂_w g) = -∫ B (∂_w ∂_v f) g` against a compactly supported map `g`, for `f`
  that is `C²` near the support of `g`.
* `TauCeti.integral_neg_fderiv_fderiv_apply_mul_eq_integral_sq`: for a continuous linear
  functional `L`, `∫ -L (∂_v² u) * L u = ∫ L (∂_v u) ^ 2`.
  `TauCeti.integrable_neg_fderiv_fderiv_apply_mul_of_hasCompactSupport`,
  `TauCeti.integrable_mul_sq_of_hasCompactSupport` and
  `TauCeti.integrable_sq_of_hasCompactSupport` record the integrability of `-L (∂_w ∂_v u) * L u`
  and of the weighted squares `g · (L u) ^ 2`.
* `TauCeti.integral_bilinear_fderiv_fderiv_apply_eq_integral_fderiv_fderiv_apply`: integration
  by parts twice, `∫ B f (∂_v ∂_w g) = ∫ B (∂_w ∂_v f) g`, for compactly supported `g`.
  `TauCeti.integrable_bilinear_of_forall_notMem_tsupport_eq_zero` records the integrability of
  a bilinear pairing of continuous maps one of which vanishes off a compact support.
* `TauCeti.integral_bilinear_fderiv_apply_comm`: the integral of `B (∂_v u) (∂_w u)` is symmetric
  in the two directions, and `TauCeti.integral_bilinForm_fderiv_apply_comm` its form for a
  bilinear form on a finite-dimensional space.
* `TauCeti.integral_bilinForm_fderiv_apply_eq_zero_of_isAlt`: for an alternating bilinear form
  the integral vanishes.
* `TauCeti.integral_fderiv_apply_eq_zero_of_integrable`: the integral of a directional derivative
  `∂_v u` vanishes when `u` and `∂_v u` are integrable, and
  `TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport` its form for a compactly supported
  `C¹` map.
  `TauCeti.integral_fderiv_eq_zero_of_hasCompactSupport` is the same statement for the whole
  derivative, and `TauCeti.setIntegral_fderiv_apply_sub_fderiv_apply_eq_zero` its form for a
  difference of two directional derivatives over a set containing both supports.
  `TauCeti.integrable_fderiv_apply_of_hasCompactSupport` records the integrability.
* `TauCeti.abs_mul_integral_bilinear_le_integral_bilinear_fderiv_apply_add`: the uncertainty
  inequality, with `TauCeti.integral_mul_bilinear_fderiv_apply_eq_neg_integral_div_two` the
  integration by parts behind it, and
  `TauCeti.abs_mul_integral_sq_le_integral_neg_fderiv_fderiv_apply_mul_add` its consequence for
  the harmonic oscillator `-∂_v² + ω² ℓ²` acting on a coordinate `L u`.
  `TauCeti.integrable_mul_bilinear_fderiv_apply_of_hasCompactSupport` records the integrability
  of the cross term `ℓ · B(u, ∂_v u)`.
* `TauCeti.integral_sum_neg_fderiv_fderiv_apply_mul_eq_integral_sum_sq`: the Dirichlet energy
  identity `∫ ⟨-∂_v² φ, φ⟩ = ∫ |∂_v φ|²` for a compactly supported `C²` map into finite coordinate
  vectors.
* `TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn`: integration by parts between a function
  `C¹` on an open set and a Lipschitz function with compact support in it.

## References

* Sébastien Gouëzel, `Mathlib/Analysis/Calculus/LineDeriv/IntegrationByParts.lean`, theorem
  `integral_bilinear_fderiv_right_eq_neg_left_of_integrable`: the integration by parts in a single
  direction that every proof here is built on.
* G. B. Folland and A. Sitaram, *The uncertainty principle: a mathematical survey*, J. Fourier
  Anal. Appl. **3** (1997), 207–238, §1, for the proof of the uncertainty inequality by
  integration by parts.
-/

public section

namespace TauCeti

open Filter MeasureTheory
open scoped Topology

variable {E V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → V}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A continuous bilinear pairing `B (p x) (q x)` of continuous maps is integrable when `q`
vanishes off the support of a compactly supported function `g`. -/
theorem integrable_bilinear_of_forall_notMem_tsupport_eq_zero [IsFiniteMeasureOnCompacts μ]
    {V' α : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [Zero α] (B : V →L[ℝ] V' →L[ℝ] W)
    {g : E → α} (hgc : HasCompactSupport g) {p : E → V} {q : E → V'} (hp : Continuous p)
    (hq : Continuous q) (hq0 : ∀ x, x ∉ tsupport g → q x = 0) :
    Integrable (fun x ↦ B (p x) (q x)) μ :=
  ((B.continuous.comp hp).clm_apply hq).integrable_of_hasCompactSupport <|
    hgc.mono' <| Function.support_subset_iff'.2 fun x hx ↦ by simp [hq0 x hx]

/-- **Integration by parts against a compactly supported map.** For a continuous bilinear map `B`,
a compactly supported `C¹` map `g` and a map `f` that is `C¹` at every point of the support of
`g`, integrating by parts in the direction `v` gives `∫ B f (∂_v g) = -∫ B (∂_v f) g`. Nothing is
assumed about `f` away from the support of `g`: it is replaced by a globally `C¹` map agreeing with
it near that support. -/
theorem integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport {V' : Type*}
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] (B : V →L[ℝ] V' →L[ℝ] W) {f : E → V}
    {g : E → V'} (hf : ∀ x ∈ tsupport g, ContDiffAt ℝ 1 f x) (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport g) (v : E) :
    ∫ x, B (f x) (fderiv ℝ g x v) ∂μ = -∫ x, B (fderiv ℝ f x v) (g x) ∂μ := by
  -- A globally `C¹` map `F` agreeing with `f` near the support of `g`.
  obtain ⟨F, hF, -, hFf⟩ := hsupp.isCompact.exists_contDiff_eventuallyEq 1 hf
  -- Off the support of `g` both integrands vanish, and on it `F` and `f` agree to first order.
  have hFf₁ : ∀ x, B (F x) (fderiv ℝ g x v) = B (f x) (fderiv ℝ g x v) := fun x ↦ by
    by_cases hx : x ∈ tsupport g
    · rw [(hFf x hx).eq_of_nhds]
    · simp [fderiv_of_notMem_tsupport ℝ hx]
  have hFf₂ : ∀ x, B (fderiv ℝ F x v) (g x) = B (fderiv ℝ f x v) (g x) := fun x ↦ by
    by_cases hx : x ∈ tsupport g
    · rw [(hFf x hx).fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  simp only [← hFf₁, ← hFf₂]
  have hdF : Continuous fun x ↦ fderiv ℝ F x v :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg0 : ∀ x, x ∉ tsupport g → g x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (integrable_bilinear_of_forall_notMem_tsupport_eq_zero B hsupp hdF hg.continuous hg0)
    (integrable_bilinear_of_forall_notMem_tsupport_eq_zero B hsupp hF.continuous
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      fun x hx ↦ by simp [fderiv_of_notMem_tsupport ℝ hx])
    (integrable_bilinear_of_forall_notMem_tsupport_eq_zero B hsupp hF.continuous hg.continuous
      hg0)
    (fun x _ ↦ hF.differentiable one_ne_zero x) fun x _ ↦ hg.differentiable one_ne_zero x

/-- **Integration by parts against a directional derivative.** For a continuous bilinear map `B`,
a compactly supported `C¹` map `g` and a map `f` that is `C²` at every point of the support of
`g`, integrating by parts in the direction `w` gives `∫ B (∂_v f) (∂_w g) = -∫ B (∂_w ∂_v f) g`.
Nothing is assumed about `f` away from the support of `g`: this is
`integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport` for the map `x ↦ ∂_v f x`. -/
theorem integral_bilinear_fderiv_apply_eq_neg_integral_fderiv_fderiv_apply {V' : Type*}
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] (B : V →L[ℝ] V' →L[ℝ] W) {f : E → V}
    {g : E → V'} (hf : ∀ x ∈ tsupport g, ContDiffAt ℝ 2 f x) (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport g) (v w : E) :
    ∫ x, B (fderiv ℝ f x v) (fderiv ℝ g x w) ∂μ =
      -∫ x, B (fderiv ℝ (fderiv ℝ f) x w v) (g x) ∂μ := by
  -- `x ↦ ∂_v f x` is `C¹` near the support of `g`, and its derivative in the direction `w` is
  -- `∂_w ∂_v f` there; off the support of `g` both integrands vanish.
  have hf' (x : E) (hx : x ∈ tsupport g) : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    (hf x hx).fderiv_right (m := 1) le_rfl
  rw [integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport B
    (f := fun x ↦ fderiv ℝ f x v) (fun x hx ↦ (hf' x hx).clm_apply contDiffAt_const) hg hsupp w]
  congr 2 with x
  by_cases hx : x ∈ tsupport g
  · rw [fderiv_clm_apply ((hf' x hx).differentiableAt one_ne_zero) (differentiableAt_const v)]
    simp
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Integration by parts twice.** For a continuous bilinear map `B`, a compactly supported `C²`
map `g` and a map `f` that is `C²` at every point of the support of `g`, the second derivative
can be moved from `g` to `f`: `∫ B f (∂_v ∂_w g) = ∫ B (∂_w ∂_v f) g`. Nothing is assumed about
`f` away from the support of `g`. -/
theorem integral_bilinear_fderiv_fderiv_apply_eq_integral_fderiv_fderiv_apply {V' : Type*}
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] (B : V →L[ℝ] V' →L[ℝ] W) {f : E → V}
    {g : E → V'} (hf : ∀ x ∈ tsupport g, ContDiffAt ℝ 2 f x) (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) (v w : E) :
    ∫ x, B (f x) (fderiv ℝ (fderiv ℝ g) x v w) ∂μ =
      ∫ x, B (fderiv ℝ (fderiv ℝ f) x w v) (g x) ∂μ := by
  -- Integrate by parts in `v` against the compactly supported `C¹` map `x ↦ ∂_w g x`, whose
  -- support lies in that of `g`, then in `w` against `g`.
  have hsnd : ∀ x, fderiv ℝ (fun y ↦ fderiv ℝ g y w) x v = fderiv ℝ (fderiv ℝ g) x v w :=
    fun x ↦ by simp [(hg.contDiffAt.hasFDerivAt_fderiv_apply le_rfl w).fderiv]
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport (μ := μ) B
    (f := f) (g := fun x ↦ fderiv ℝ g x w)
    (fun x hx ↦ (hf x (tsupport_fderiv_apply_subset ℝ w hx)).of_le one_le_two)
    ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
    (hgc.fderiv_apply (𝕜 := ℝ) w) v
  simp only [hsnd] at h
  rw [h, integral_bilinear_fderiv_apply_eq_neg_integral_fderiv_fderiv_apply B hf
    (hg.of_le (by norm_num)) hgc v w, neg_neg]

/-- The integral of a directional derivative `∂_v u` of a differentiable integrable map vanishes
when `∂_v u` is integrable as well. -/
theorem integral_fderiv_apply_eq_zero_of_integrable (hu : Differentiable ℝ u)
    (hint : Integrable u μ) {v : E} (hint' : Integrable (fun x ↦ fderiv ℝ u x v) μ) :
    ∫ x, fderiv ℝ u x v ∂μ = 0 := by
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := μ)
    (f := fun _ ↦ (1 : ℝ)) (g := u) (v := v) (by simp) (by simpa using hint')
    (by simpa using hint) (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ hu x)
  simpa using h

/-- The integral of a directional derivative of a compactly supported `C¹` map vanishes. -/
theorem integral_fderiv_apply_eq_zero_of_hasCompactSupport (hu : ContDiff ℝ 1 u)
    (hsupp : HasCompactSupport u) (v : E) : ∫ x, fderiv ℝ u x v ∂μ = 0 :=
  integral_fderiv_apply_eq_zero_of_integrable (hu.differentiable one_ne_zero)
    (hu.continuous.integrable_of_hasCompactSupport hsupp)
    (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hsupp.fderiv_apply (𝕜 := ℝ) v))

omit [FiniteDimensional ℝ E] in
/-- A directional derivative of a compactly supported `C¹` map is integrable. -/
theorem integrable_fderiv_apply_of_hasCompactSupport (hu : ContDiff ℝ 1 u)
    (hsupp : HasCompactSupport u) (v : E) : Integrable (fun x ↦ fderiv ℝ u x v) μ :=
  ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hsupp.fderiv_apply (𝕜 := ℝ) v)

section Uncertainty

variable {B : V →L[ℝ] V →L[ℝ] ℝ} {ℓ : E →L[ℝ] ℝ} {v : E}

end Uncertainty

variable [FiniteDimensional ℝ V]

section Lipschitz

open Filter Set
open scoped NNReal Topology

variable {g : E → ℝ} {L : ℝ≥0}

end Lipschitz

end TauCeti

end
