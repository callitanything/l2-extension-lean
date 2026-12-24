/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/MeasureTheory/Function/Lp/Convolution/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.Translation
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Restriction
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Convolution with an integrable kernel as an operator on `Lᵖ`

On a measurable additive group `G` with an s-finite right-invariant measure `μ`, for instance
an additive Haar measure on a finite-dimensional real normed space, the classical
convolution `(k ⋆ f)(x) = ∫ t, k(t) • f(x - t) dμ(t)` of `k ∈ L¹(μ; 𝕜)`, with `𝕜` real or
complex, and `f ∈ Lᵖ(μ; X)` has an integrand `t ↦ k(t) • f(x - t)` that is integrable for
almost every `x`, lies in `Lᵖ(μ; X)` for every `1 ≤ p ≤ ∞`, and its class does not depend on the
representatives of `k` and `f`. The first part of the file bundles it as a continuous bilinear map
`MeasureTheory.Lp.addConvolutionL μ p : L¹(μ; 𝕜) →L[𝕜] Lᵖ(μ; X) →L[𝕜] Lᵖ(μ; X)` of norm at most
one, which is Young's inequality. This includes the endpoint `p = ∞`, where translation is not
continuous on `L∞` and the translate-integral description below is not available.

Let `k` be an integrable real function on a finite-dimensional real normed space `E` with an
additive Haar measure `μ`, and let `1 ≤ p < ∞`. Convolution with `k` acts on `Lᵖ(μ; F)` by the
`Lᵖ`-valued Bochner integral

`f ↦ ∫ y, k(y) • f(· - y) dμ(y)`,

which is an average of translates of `f`. Taking the integral in `Lᵖ` rather than pointwise
avoids any choice of representative: translation is a strongly continuous family of linear
isometries of `Lᵖ` for `p < ∞`, so the integrand is Bochner integrable as soon as `k` is.

This file bundles that integral as a continuous linear operator, identifies it almost
everywhere with the classical pointwise convolution, and proves the two facts on which a
convolution semigroup rests:

* **Young's inequality** for an `L¹` kernel: the operator norm is at most `∫ ‖k‖`, that is,
  `‖k ⋆ f‖_p ≤ ‖k‖₁ ‖f‖_p`;
* **associativity**: convolving with `k₁ ⋆ k₂` is convolving with `k₂` and then with `k₁`.

It also proves that the dilations `k_ε(y) = ε⁻ᵈ k(ε⁻¹ • y)` of any integrable kernel, with
`d` the dimension of `E`, form an approximate identity: `k_ε ⋆ f → (∫ k) • f` in `Lᵖ` as
`ε → 0⁺`, with no sign, normalization or support condition on `k`. This is proved for real or
complex kernels acting on Banach-valued functions through the `Lᵖ`-valued integral of
translates: after the substitution `y = ε • z` the integrand is `k(z) • f(· - ε • z)`, which tends
to `k(z) • f` and is dominated by `‖k(z)‖ ‖f‖_p`. The underlying convergence of dilated-kernel
averages of a bounded function continuous at `0`, `TauCeti.tendsto_integral_comp_inv_smul_smul`,
is in `TauCeti.MeasureTheory.Integral.Dilation`.

## Main declarations

* `MeasureTheory.Lp.addConvolutionL`: convolution `L¹(μ; 𝕜) × Lᵖ(μ; X) → Lᵖ(μ; X)` on an
  additive group, for `1 ≤ p ≤ ∞`, as a continuous bilinear map.
* `MeasureTheory.Lp.coeFn_addConvolutionL`: its values are represented almost everywhere by the
  pointwise convolution `k ⋆ f`.
* `MeasureTheory.Lp.norm_addConvolutionL_apply_le`: Young's inequality `‖k ⋆ f‖_p ≤ ‖k‖₁ ‖f‖_p`.
* `MeasureTheory.Lp.compLpL_addConvolutionL`: convolution commutes with postcomposition by a
  continuous linear map between Banach spaces.
* `TauCeti.addConvolutionL_toL1_eq_integral_smul_translateLp`: for `p < ∞` and a real or complex
  kernel, `MeasureTheory.Lp.addConvolutionL` at the `L¹` class of the kernel is the `Lᵖ`-valued
  integral `∫ y, k(y) • f(· - y) dμ(y)` of translates; `TauCeti.convolutionLp_eq_addConvolutionL`
  is the resulting identification with the translate-integral operator `TauCeti.convolutionLp`.
* `TauCeti.convolutionLp`: convolution with a real kernel as a continuous linear operator on
  `Lᵖ`; it is zero when the kernel is not integrable.
* `TauCeti.convolutionLp_apply`: the defining `Lᵖ`-valued Bochner integral.
* `TauCeti.norm_convolutionLp_le`: Young's inequality `‖k ⋆ f‖_p ≤ ‖k‖₁ ‖f‖_p`.
* `TauCeti.convolutionLp_convolution`: `(k₁ ⋆ k₂) ⋆ f = k₁ ⋆ (k₂ ⋆ f)`.
* `TauCeti.convolutionLp_zero`, `TauCeti.convolutionLp_add`, `TauCeti.convolutionLp_smul`,
  `TauCeti.convolutionLp_neg`, `TauCeti.convolutionLp_sub`: the operator is linear in the
  integrable kernel, so Young's inequality also bounds the distance
  between two convolution operators by the `L¹` distance of their kernels.
* `TauCeti.convolutionLp_comp_comm`: convolution operators commute.
* `TauCeti.adjoint_convolutionLp`: on `L²`, the adjoint of convolution with `k` is convolution with
  the reflected kernel `k(-·)`.
* `TauCeti.integral_smul_translateLp_ae_eq_convolution`: for a real or complex kernel, the
  `Lᵖ`-valued integral of translates is represented almost everywhere by the classical pointwise
  convolution `(k ⋆ f)(x) = ∫ y, k(y) • f(x - y) dμ(y)`.
* `TauCeti.convolutionLp_ae_eq_convolution`: the same representative for the operator
  `TauCeti.convolutionLp`; `TauCeti.convolutionLp_ae_eq_convolution_coeFn` is the same for an
  element of `Lᵖ`.
* `TauCeti.convolutionLp_nonneg`: convolution with a nonnegative kernel preserves positivity.
* `TauCeti.integral_convolutionLp`: on `L¹`, `∫ k ⋆ f = (∫ k) • ∫ f`.
* `MeasureTheory.Integrable.convolution_integrand_restrict`: on a set of finite measure, the
  convolution integrand `(x, y) ↦ k(y) • f(x - y)` of an `L¹` kernel and an `Lᵖ` function is
  integrable, which justifies local Fubini arguments.
* `ContinuousLinearMap.map_convolutionLp`: a bounded operator `Lᵖ → Lᵠ` that commutes with
  translations commutes with convolutions; `TauCeti.compLpL_convolutionLp` is the case of
  postcomposition by a continuous linear map between Banach spaces.
* `TauCeti.tendsto_integral_comp_inv_smul_smul_translateLp`: for an integrable real or complex
  kernel `k`, the averages `∫ y, k_ε(y) • f(· - y) dμ(y)` converge to `(∫ k) • f` in `Lᵖ`.
* `TauCeti.tendsto_addConvolutionL_comp_inv_smul`: for an integrable real or complex kernel,
  `k_ε ⋆ f → (∫ k) • f` in `Lᵖ` as `ε → 0⁺`, where `k_ε ⋆ f` is `MeasureTheory.Lp.addConvolutionL`
  at the `L¹` class of `k_ε`, and
  `MeasureTheory.Integrable.norm_addConvolutionL_comp_inv_smul_apply_le` is Young's bound
  `‖k_ε ⋆ f‖_p ≤ (∫ ‖k‖) ‖f‖_p`, uniformly in `ε`, for every `1 ≤ p ≤ ∞`.
  `TauCeti.tendsto_eLpNorm_convolution_comp_inv_smul_sub` is the same convergence read on
  functions, for the classical pointwise convolution `k_ε ⋆ f`.
* `TauCeti.tendsto_convolutionLp_comp_inv_smul`: the same convergence for a real kernel and the
  operator `TauCeti.convolutionLp`, and `TauCeti.norm_convolutionLp_comp_inv_smul_le` bounds the
  operator norms of these convolutions by `∫ ‖k‖`, uniformly in `ε`.

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed.,
  Section 8.2; Theorem 8.14 for dilations of an integrable kernel.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Theorem 4.15.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Lemma 1.2.30 (Young's inequality, including the endpoint `p = ∞` by the authors' errata) and
  Proposition 1.2.32, for Banach-valued functions.
-/

public section

noncomputable section

namespace MeasureTheory.Lp

open ContinuousLinearMap Filter
open scoped Convolution ENNReal

/-! ### Convolution of `L¹` with `Lᵖ` on an additive group

On a measurable additive group with an s-finite right-invariant measure, such as an additive
Haar measure on a finite-dimensional real normed space, the convolution
`(k ⋆ f)(x) = ∫ t, k(t) • f(x - t) dμ(t)` of `k ∈ L¹(μ; 𝕜)` and `f ∈ Lᵖ(μ; X)` has an integrand
that is integrable at almost every `x`, and lies in `Lᵖ(μ; X)` for every `1 ≤ p ≤ ∞`
(`MeasureTheory.Integrable.ae_convolution_exists_of_memLp` and
`MeasureTheory.Integrable.memLp_convolution`), and its
almost-everywhere class does not depend on the representatives of `k` and `f`
(`MeasureTheory.convolution_congr`). -/

variable {G X : Type*} [MeasurableSpace G] [AddGroup G] [MeasurableAdd₂ G]
  [MeasurableNeg G] {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X]

variable [SMulCommClass ℝ 𝕜 X]

end NontriviallyNormedField

end MeasureTheory.Lp

namespace TauCeti

open ContinuousLinearMap _root_.MeasureTheory
open scoped Convolution ENNReal

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

open scoped Classical in
/-- Convolution with a real kernel `k`, as a continuous linear operator on `Lᵖ` for `p < ∞`:
for integrable `k` it sends `f` to the `Lᵖ`-valued Bochner integral `∫ y, k y • f(· - y) dμ`
(`TauCeti.convolutionLp_apply`). It is defined to be zero when `k` is not integrable.

As with `MeasureTheory.integral`, completeness of `F` is not part of the definition: the
Bochner integral vanishes unless `Lᵖ(μ; F)` is complete, so the operator is the advertised
convolution precisely when `F` is a Banach space. Its norm is at most `∫ ‖k‖` in either case
(`TauCeti.norm_convolutionLp_le`). -/
def convolutionLp (hp : p ≠ ∞) (k : E → ℝ) (μ : Measure E) [μ.IsAddHaarMeasure] :
    Lp F p μ →L[ℝ] Lp F p μ :=
  if hk : Integrable k μ then
    LinearMap.mkContinuous
      { toFun f := ∫ y, k y • μ.translateLp p (-y) f ∂μ
        map_add' f g := by
          simp only [map_add, smul_add]
          exact integral_add (integrable_smul_translateLp hp hk f)
            (integrable_smul_translateLp hp hk g)
        map_smul' c f := by
          simp only [map_smul, smul_comm _ c, integral_smul, RingHom.id_apply] }
      (∫ y, ‖k y‖ ∂μ) fun f ↦ by
        refine (norm_integral_le_of_norm_le (hk.norm.mul_const ‖f‖) (ae_of_all _ fun y ↦ ?_)).trans
          (integral_mul_const _ _).le
        rw [norm_smul, LinearIsometryEquiv.norm_map]
  else 0

/-- The defining `Lᵖ`-valued Bochner integral of convolution with an integrable kernel. -/
theorem convolutionLp_apply (hp : p ≠ ∞) {k : E → ℝ} (hk : Integrable k μ) (f : Lp F p μ) :
    convolutionLp hp k μ f = ∫ y, k y • μ.translateLp p (-y) f ∂μ := by
  simp only [convolutionLp, hk, ↓reduceDIte, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]

/-- On a set `s` of finite measure, the convolution integrand `(x, y) ↦ k(y) • f(x - y)` of an
integrable kernel `k` and an `Lᵖ` function `f` is integrable: `∫_s ‖f(x - y)‖ dx` is bounded
uniformly in `y` by the `Lᵖ` norm of `f` times a constant depending only on `s` and `p`. The
kernel may be real or complex. -/
theorem _root_.MeasureTheory.Integrable.convolution_integrand_restrict {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] {k : E → 𝕜} (hk : Integrable k μ) {f : E → F}
    (hf : MemLp f p μ) {s : Set E} (hμs : μ s < ∞) :
    Integrable (Function.uncurry fun x y ↦ k y • f (x - y)) ((μ.restrict s).prod μ) := by
  have _ : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
  have hmeas : AEStronglyMeasurable (Function.uncurry fun x y ↦ k y • f (x - y))
      ((μ.restrict s).prod μ) :=
    (hk.aestronglyMeasurable.convolution_integrand (lsmul 𝕜 𝕜) hf.aestronglyMeasurable).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  -- The restriction to `s` of a translate of `f`, as an `L¹(s)` class, has norm at most `C`.
  set R := Set.LpToL1RestrictCLM (𝕜 := ℝ) (F := F) (p := p) s hμs
  have hbound (y : E) : ∫ x in s, ‖f (x - y)‖ ∂μ ≤ ‖R‖ * ‖hf.toLp f‖ := by
    calc ∫ x in s, ‖f (x - y)‖ ∂μ = ‖R (μ.translateLp p (-y) (hf.toLp f))‖ := by
          rw [L1.norm_eq_integral_norm]
          refine integral_congr_ae ?_
          filter_upwards [Set.LpToL1RestrictCLM_coeFn (𝕜 := ℝ) s hμs
            (μ.translateLp p (-y) (hf.toLp f)),
            ae_restrict_of_ae (hf.coeFn_translateLp_toLp (-y))] with x hx hx'
          rw [hx, hx', sub_eq_add_neg]
      _ ≤ ‖R‖ * ‖hf.toLp f‖ := by
          rw [← LinearIsometryEquiv.norm_map (μ.translateLp p (-y)) (hf.toLp f)]
          exact R.le_opNorm _
  refine (integrable_prod_iff' hmeas).2 ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
  · exact (((hf.comp_measurePreserving (measurePreserving_sub_right μ y)).restrict s).integrable
      Fact.out).smul (k y)
  · refine (hk.norm.mul_const (‖R‖ * ‖hf.toLp f‖)).mono' hmeas.prod_swap.norm.integral_prod_right'
      (ae_of_all _ fun y ↦ ?_)
    simp only [Function.uncurry_apply_pair, norm_smul, integral_const_mul]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hbound y) (norm_nonneg _)

/-- **The pointwise representative of an average of translates.** For an integrable real or
complex kernel `k` and `f ∈ Lᵖ`, `p < ∞`, the `Lᵖ`-valued Bochner integral
`∫ y, k(y) • f(· - y) dμ(y)` is represented almost everywhere by the classical convolution
`(k ⋆ f)(x) = ∫ y, k(y) • f(x - y) dμ(y)`. -/
theorem integral_smul_translateLp_ae_eq_convolution {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] (hp : p ≠ ∞) {k : E → 𝕜}
    (hk : Integrable k μ) {f : E → F} (hf : MemLp f p μ) :
    ∫ y, k y • μ.translateLp p (-y) (hf.toLp f) ∂μ =ᵐ[μ] k ⋆[lsmul 𝕜 𝕜, μ] f := by
  by_cases hF : CompleteSpace F
  swap
  -- For incomplete `F` both sides vanish: `Lᵖ(μ; F)` is incomplete too unless it is trivial.
  · have h₀ : (∫ y, k y • μ.translateLp p (-y) (hf.toLp f) ∂μ : Lp F p μ) = 0 := by
      by_cases hL : CompleteSpace (Lp F p μ)
      · have : Subsingleton (Lp F p μ) := not_nontrivial_iff_subsingleton.1 fun _ ↦
          hF (completeSpace_of_completeSpace_Lp F p μ)
        exact Subsingleton.elim _ _
      · exact integral_of_not_completeSpace hL
    filter_upwards [Lp.coeFn_zero F p μ] with x hx
    rw [h₀, hx, Pi.zero_apply, convolution_def, integral_of_not_completeSpace hF]
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ hμs ↦ ?_) (fun s _ hμs ↦ ?_) fun s _ hμs ↦ ?_
  · have _ : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
    exact ((Lp.memLp _).restrict s).integrable Fact.out
  · have h := (hk.convolution_integrand_restrict hf hμs).integral_prod_left
    simp only [Function.uncurry_apply_pair] at h
    exact h.congr (ae_of_all _ fun x ↦ convolution_lsmul.symm)
  -- Integrate over `s` inside the `Lᵖ`-valued integral, then exchange the two integrals.
  set S := Set.setIntegralLp (𝕜 := ℝ) (F := F) (p := p) s hμs
  calc ∫ x in s, (∫ y, k y • μ.translateLp p (-y) (hf.toLp f) ∂μ : Lp F p μ) x ∂μ
      = S (∫ y, k y • μ.translateLp p (-y) (hf.toLp f) ∂μ) :=
        (Set.setIntegralLp_apply s hμs _).symm
    _ = ∫ y, ∫ x in s, k y • f (x - y) ∂μ ∂μ := by
        rw [← S.integral_comp_comm (integrable_smul_translateLp hp hk _)]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [Set.setIntegralLp_apply]
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [Lp.coeFn_smul (k y) (μ.translateLp p (-y) (hf.toLp f)),
          hf.coeFn_translateLp_toLp (-y)] with x h₁ h₂
        rw [h₁, Pi.smul_apply, h₂, sub_eq_add_neg]
    _ = ∫ x in s, (k ⋆[lsmul 𝕜 𝕜, μ] f) x ∂μ := by
        rw [← integral_integral_swap (hk.convolution_integrand_restrict hf hμs)]
        simp only [convolution_lsmul]

/-- **The pointwise representative of `convolutionLp`.** For an integrable kernel `k` and
`f ∈ Lᵖ`, the `Lᵖ` class `convolutionLp hp k μ f` is represented almost everywhere by the
classical convolution `(k ⋆ f)(x) = ∫ y, k(y) • f(x - y) dμ(y)`. -/
theorem convolutionLp_ae_eq_convolution (hp : p ≠ ∞) {k : E → ℝ}
    (hk : Integrable k μ) {f : E → F} (hf : MemLp f p μ) :
    convolutionLp hp k μ (hf.toLp f) =ᵐ[μ] k ⋆[lsmul ℝ ℝ, μ] f := by
  rw [convolutionLp_apply hp hk]
  exact integral_smul_translateLp_ae_eq_convolution hp hk hf

open Filter Module
open scoped Topology

/-! ### Dilations of an integrable kernel

For `ε > 0` the dilation `k_ε(y) = ε⁻ᵈ k(ε⁻¹ • y)` of a kernel `k`, where `d` is the dimension of
`E`, has the same integral as `k`. The averages of a bounded function `g` continuous at `0` against
`k_ε` converge to `(∫ k) • g 0` as `ε → 0⁺` (`TauCeti.tendsto_integral_comp_inv_smul_smul`). No
sign, normalization or support condition on `k` is needed, and the kernel may be real or complex.
Applied to the translates `y ↦ f(· - y)` of an `Lᵖ` function, this is the `Lᵖ` convergence of the
dilated convolutions `k_ε ⋆ f` to `(∫ k) • f`. -/

section Dilation

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]
  [IsScalarTower ℝ 𝕜 V]

end Dilation

end TauCeti
