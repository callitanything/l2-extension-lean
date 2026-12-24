/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/ParametricIntegral/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.Topology.Compactness.Compact
public import TauCeti.Topology.Compactness.Normed
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ContDiff.IsOpen
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Compact-parameter integration

This file develops regularity of weighted integrals over compact parameter spaces, using
Mathlib's continuity and differentiation theorems for integrals. Continuous differentiability
is preserved at every finite or infinite order and with independent domain and codomain universes.
These results supply the analytic regularity used by smooth Hadamard factorization, differential
forms and kernel integrals.

The file also differentiates a parametrized interval integral `x ↦ ∫ t in a..b, G (x, t)` in a
real parameter `x` at a point `x₀`, assuming only that `G` is `C¹` on an open set containing the
compact segment `{x₀} × [a, b]`: the derivative is the integral of the partial derivative of `G`
in `x`. When `G` is `C²` there, the integral can be differentiated twice at `x₀`, and its second
derivative is the integral of the second partial derivatives
(`TauCeti.hasDerivAt_deriv_intervalIntegral_of_contDiffOn`).

Iterated derivatives also pass under an interval integral `x ↦ ∫ s in a..b, u s x` of a family of
`C^N` functions, provided each derivative `D^k (u s) x`, `k ≤ N`, is measurable in `s` and bounded
uniformly in `x` by an integrable function of `s`
(`TauCeti.iteratedFDeriv_intervalIntegral`, `TauCeti.contDiff_intervalIntegral`). No joint
regularity in `(s, x)` is needed, and the bounds may blow up at the ends of the interval. This is
the form needed for time integrals of heat-kernel convolutions, whose derivatives are singular at
the final time.

For a compact parameter space `α` mapped continuously into a topological space `P` by `ι`, an
integrable weight `g` on `α` preserves integrability and continuity of the integrand in a
topological parameter space `E`. No countability assumption on these spaces is needed.

When `E` and `P` are normed spaces and `F` is `C^n` on an open set `W ⊆ E × P`, the integral
`x ↦ ∫ y, g y • F (x, ι y) ∂μ` is `C^n` on every set `U` with `U × ι(α) ⊆ W`
(`TauCeti.contDiffOn_integral_smul_of_contDiffOn`), with derivative the integral of the partial
derivatives of `F` in `x` (`TauCeti.hasFDerivAt_integral_smul_of_contDiffOn`).  The weight need
not be continuous; this is the regularity of kernel integrals such as the Poisson integral of
integrable boundary data on a sphere.

The parameter space `α` itself need carry no differentiable structure. If `F (x, y)` is `C^n` in
`x` on an open set `U` for each `y`, and its partial derivatives in `x` of every order `k ≤ n`
are jointly continuous on `U × α`, then `x ↦ ∫ y, g y • F (x, y) ∂μ` is `C^n` on `U`
(`TauCeti.contDiffOn_integral_smul_of_continuousOn_iteratedFDeriv`), with derivative the integral
of the partial derivatives (`TauCeti.hasFDerivAt_integral_smul_of_continuousOn_fderiv`). This is
the form needed for averages over a compact group acting smoothly. A `C^n` integrand on an open
subset of `E × P`, for a normed space `P`, has jointly continuous partial derivatives in `x`
(`ContDiffOn.continuousOn_iteratedFDeriv_partial`, in
`TauCeti.Analysis.Calculus.IteratedFDeriv.Prod`).

If `F` is only `C^n` on a set `W ⊇ s × ι(α)` with unique derivatives, not necessarily open, for a
convex set `s` with unique derivatives, the integral is `C^n` on `s`
(`Convex.contDiffOn_integral_smul_of_contDiffOn`), with derivative within `s` the integral of the
partial derivatives within `s` (`Convex.hasFDerivWithinAt_integral_smul_of_contDiffOn`). This
is the regularity of the Poincaré homotopy operator on a closed half-ball. The same holds for the
integral `x ↦ ∫ y in k, F (x, y) ∂ν` over a compact set `k ⊆ P` of finite measure
(`Convex.contDiffOn_setIntegral_of_contDiffOn`), the form used in charts at boundary points of a
manifold.

For a family `f : Y → E → F` with compact topological parameter `Y`, smooth slices on an
open set and jointly continuous spatial jets, integration preserves smoothness
(`TauCeti.contDiffOn_integral_of_continuous_jets`) and has the integrated spatial Taylor series
(`TauCeti.hasFTaylorSeriesUpToOn_integral_of_continuous_jets`), whose derivative clause,
differentiating each integrated `k`-th jet into the curried integrated `(k + 1)`-th jet, is
`TauCeti.hasFDerivAt_integral_iteratedFDeriv_of_continuous_jets`. All iterated spatial derivatives
commute with integration (`TauCeti.iteratedFDeriv_integral_of_continuous_jets`).

## References

* Lean-Atiyah-Singer, `AtiyahSinger/Analysis/CompactJetIntegral.lean`:
  the source formalization of continuous-jet integration.
  <https://github.com/alpha-squared-labs/Lean-Atiyah-Singer>.
* Mathlib, `hasFDerivAt_integral_of_continuousOn_fderiv`:
  differentiation of compact-parameter integrals.
* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Chapter III,
  proof of Theorem 9.7, p. 214: compact-group averaging of operator homotopies.
  The continuous-jet integral lemmas are supplementary analytic inputs in the
  source formalization.
  <https://doi.org/10.1515/9781400883912>.
-/

public section

noncomputable section

open MeasureTheory
open scoped ContDiff Interval

universe u v

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace TauCeti

/-! ### Iterated derivatives under an interval integral -/

section IteratedFDeriv

variable [CompleteSpace F] {μ : Measure ℝ} {a b : ℝ} {u : ℝ → E → F}

end IteratedFDeriv

/-! ### Integration against a weight over a compact parameter space -/

section CompactParameter

open Filter Set
open scoped Topology

variable {α : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] {μ : Measure α} {g : α → ℝ}

section Topological

variable {E P : Type*} [TopologicalSpace E] [TopologicalSpace P] {ι : α → P} {W : Set (E × P)}

/-- An integrable weight on a compact space times a function continuous along `{x} × ι(α)` is
integrable. -/
theorem integrable_smul_of_continuousOn {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : E × P → H} (hg : Integrable g μ) (hι : Continuous ι) (hF : ContinuousOn F W) {x : E}
    (hx : ∀ y, (x, ι y) ∈ W) :
    Integrable (fun y ↦ g y • F (x, ι y)) μ := by
  have hφ : Continuous fun y ↦ F (x, ι y) := hF.comp_continuous (continuous_const.prodMk hι) hx
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  have hm := hφ.stronglyMeasurable_of_support_subset_isCompact isCompact_univ (subset_univ _)
  exact hg.smul_bdd C hm.aestronglyMeasurable (ae_of_all _ fun y ↦ hC y (mem_univ y))

end Topological

/-! ### Parameters with continuous partial derivatives

The parameter space `α` carries no differentiable structure. The integrand is only required to
be `C^n` in `x` for each fixed parameter, with its partial derivatives in `x` of every order up to
`n` jointly continuous in `(x, y)`. This is the setting of an average over a compact group, which
is a manifold but not an open subset of a normed space. The results for a `C^n` integrand on an
open subset of `E × P` below are the special case of the integrand `(x, y) ↦ F (x, ι y)`. -/

section PartialDerivatives

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

/-- **Differentiation under the integral sign with continuous partial derivatives.** If `F` is
continuous on `U × α`, differentiable in `x` on the open set `U` for every parameter `y`, and its
partial derivative in `x` is continuous on `U × α`, then integrating `F (x, y)` against an
integrable weight `g` over the compact space `α` is differentiable on `U`, with derivative the
integral of the partial derivatives. -/
theorem hasFDerivAt_integral_smul_of_continuousOn_fderiv {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : E × α → G} (hg : Integrable g μ) (hU : IsOpen U)
    (hF : ContinuousOn F (U ×ˢ univ)) (hdiff : ∀ y, DifferentiableOn ℝ (fun x ↦ F (x, y)) U)
    (hD : ContinuousOn (fun p : E × α ↦ fderiv ℝ (fun x ↦ F (x, p.2)) p.1) (U ×ˢ univ))
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (fun x ↦ ∫ y, g y • F (x, y) ∂μ)
      (∫ y, g y • fderiv ℝ (fun x ↦ F (x, y)) x₀ ∂μ) x₀ := by
  set D : E × α → E →L[ℝ] G := fun p ↦ fderiv ℝ (fun x ↦ F (x, p.2)) p.1
  have hW : IsOpen (U ×ˢ (univ : Set α)) := hU.prod isOpen_univ
  have hmem : ∀ y, (x₀, id y) ∈ U ×ˢ (univ : Set α) := fun y ↦ ⟨hx₀, mem_univ y⟩
  have hderiv : ∀ p ∈ U ×ˢ (univ : Set α), HasFDerivAt (fun x ↦ F (x, p.2)) (D p) p.1 :=
    fun p hp ↦ ((hdiff p.2).differentiableAt (hU.mem_nhds hp.1)).hasFDerivAt
  obtain ⟨C, hC⟩ := isCompact_univ.exists_eventually_norm_le hW
    (fun y _ ↦ hD.continuousAt (hW.mem_nhds (hmem y))) (fun y _ ↦ hmem y)
  simp only [mem_univ, forall_const] at hC
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun x y ↦ g y • D (x, y))
    (bound := fun y ↦ ‖g y‖ * C) hC ?_
    (integrable_smul_of_continuousOn hg continuous_id hF hmem)
    (integrable_smul_of_continuousOn hg continuous_id hD hmem).aestronglyMeasurable ?_
    (hg.norm.mul_const C) ?_
  · filter_upwards [hC] with x hx
    exact (integrable_smul_of_continuousOn hg continuous_id hF
      fun y ↦ (hx y).1).aestronglyMeasurable
  · refine ae_of_all _ fun y x hx ↦ ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hx y).2 (norm_nonneg _)
  · exact ae_of_all _ fun y x hx ↦ (hderiv (x, y) (hx y).1).const_smul (g y)

/-- **Smoothness of integrals with continuous partial derivatives.** Let `F` be `C^n` in `x` on
the open set `U` for every parameter `y` of the compact space `α`, with partial derivatives in `x`
of every order `k ≤ n` jointly continuous on `U × α`. Then integrating `F (x, y)` against an
integrable weight `g` is `C^n` in `x` on `U`. -/
theorem contDiffOn_integral_smul_of_continuousOn_iteratedFDeriv {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ∞} {F : E × α → G} (hg : Integrable g μ)
    (hU : IsOpen U) (hF : ∀ y, ContDiffOn ℝ n (fun x ↦ F (x, y)) U)
    (hcont : ∀ k : ℕ, (k : ℕ∞) ≤ n → ContinuousOn
      (fun p : E × α ↦ iteratedFDeriv ℝ k (fun x ↦ F (x, p.2)) p.1) (U ×ˢ univ)) :
    ContDiffOn ℝ n (fun x ↦ ∫ y, g y • F (x, y) ∂μ) U := by
  rw [contDiffOn_iff_forall_nat_le]
  intro m hm
  have hkn : ∀ k ≤ m, (k : ℕ∞) ≤ n := fun k hk ↦ (Nat.cast_le.mpr hk).trans hm
  refine contDiffOn_of_locally_contDiffOn fun x₀ hx₀ ↦ ?_
  -- Near `x₀`, the partial derivatives of every order `k ≤ m` are bounded uniformly in `y`.
  have hW : IsOpen (U ×ˢ (univ : Set α)) := hU.prod isOpen_univ
  have hmem : ∀ y, (x₀, id y) ∈ U ×ˢ (univ : Set α) := fun y ↦ ⟨hx₀, mem_univ y⟩
  choose C hC using fun k : Iic m ↦ isCompact_univ.exists_eventually_norm_le hW
    (fun y _ ↦ (hcont k (hkn k k.property)).continuousAt (hW.mem_nhds (hmem y))) (fun y _ ↦ hmem y)
  obtain ⟨V, hV, hVo, hx₀V⟩ := mem_nhds_iff.1 (eventually_all.2 hC)
  refine ⟨V, hVo, hx₀V, ?_⟩
  have hs : IsOpen (U ∩ V) := hU.inter hVo
  have hUV : ∀ x ∈ U ∩ V, ∀ y, (x, id y) ∈ U ×ˢ (univ : Set α) := fun x hx y ↦ ⟨hx.1, mem_univ y⟩
  -- The weighted Taylor series of the integrand, in the form required by Mathlib.
  have hT (y : α) : HasFTaylorSeriesUpToOn m (fun x ↦ g y • F (x, y))
      (fun x k ↦ g y • iteratedFDeriv ℝ k (fun x ↦ F (x, y)) x) (U ∩ V) :=
    ((((hF y).of_le (by exact_mod_cast hm)).mono inter_subset_left).ftaylorSeriesWithin
      hs.uniqueDiffOn |>.continuousLinearMap_comp (g y • ContinuousLinearMap.id ℝ G)).congr_series
      fun k _ x hx ↦ by
        ext v
        simp [ftaylorSeriesWithin, iteratedFDerivWithin_of_isOpen k hs hx]
  have hInt := hasFTaylorSeriesUpToOn_integral_of_le_bound (μ := μ) (n := (m : ℕ∞))
    (bound := fun k y ↦ ‖g y‖ * if hk : k ≤ m then C ⟨k, hk⟩ else 0) hs
    (fun x hx k hk ↦ (integrable_smul_of_continuousOn (F := fun p : E × α ↦
      iteratedFDeriv ℝ k (fun x ↦ F (x, p.2)) p.1) hg continuous_id
      (hcont k (hkn k (by exact_mod_cast hk))) (hUV x hx)).aestronglyMeasurable)
    (ae_of_all _ fun y x hx k hk ↦ ?_) (fun k _ ↦ hg.norm.mul_const _) (ae_of_all _ hT)
  · exact hInt.contDiffOn
  · have hk' : k ≤ m := by exact_mod_cast hk
    simp only [norm_smul, hk', ↓reduceDIte]
    exact mul_le_mul_of_nonneg_left ((hV hx.2 ⟨k, hk'⟩ y (mem_univ y)).2) (norm_nonneg _)

end PartialDerivatives

variable {E : Type u} {P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : α → P} {W : Set (E × P)}

/-- **Differentiation under the integral sign over a compact parameter space.** If `F` is `C¹`
on an open set `W ⊆ E × P` containing `{x₀} × ι(α)`, then integrating `F (x, ι y)` against an
integrable weight `g` is differentiable at `x₀`, with derivative the integral of the partial
derivative of `F` in `x`. -/
theorem hasFDerivAt_integral_smul_of_contDiffOn {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : E × P → G} (hg : Integrable g μ) (hι : Continuous ι) (hW : IsOpen W)
    (hF : ContDiffOn ℝ 1 F W) {x₀ : E} (hx₀ : ∀ y, (x₀, ι y) ∈ W) :
    HasFDerivAt (fun x ↦ ∫ y, g y • F (x, ι y) ∂μ)
      (∫ y, g y • fderiv ℝ (fun x ↦ F (x, ι y)) x₀ ∂μ) x₀ := by
  -- `{x₀} × ι(α)` has an open neighbourhood `U × ι(α)` inside `W`, by compactness of `α`.
  let U : Set E := {x | ∀ y, (x, ι y) ∈ W}
  have hc : Continuous fun p : E × α ↦ (p.1, ι p.2) :=
    continuous_fst.prodMk (hι.comp continuous_snd)
  have hU : IsOpen U := isOpen_forall_prodMk_mem hι hW
  have hUW : ∀ p ∈ U ×ˢ (univ : Set α), (p.1, ι p.2) ∈ W := fun p hp ↦ hp.1 p.2
  have hFy (y : α) : ContDiffOn ℝ 1 (fun x ↦ F (x, ι y)) U :=
    hF.comp (contDiffOn_id.prodMk contDiffOn_const) fun x hx ↦ hx y
  exact hasFDerivAt_integral_smul_of_continuousOn_fderiv (F := fun p ↦ F (p.1, ι p.2)) hg hU
    (hF.continuousOn.comp hc.continuousOn hUW) (fun y ↦ (hFy y).differentiableOn one_ne_zero)
    ((ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hF) hW).continuousOn.comp
      hc.continuousOn hUW) hx₀

/-- **Smoothness of integrals over a compact parameter space.** If `F` is `C^n` on an open set
`W ⊆ E × P` and `{x} × ι(α) ⊆ W` for every `x` in a set `U`, then integrating `F (x, ι y)`
against an integrable weight `g` is `C^n` in `x` on `U`. -/
theorem contDiffOn_integral_smul_of_contDiffOn {G : Type v} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {n : ℕ∞} {F : E × P → G} (hg : Integrable g μ)
    (hι : Continuous ι) (hW : IsOpen W) (hF : ContDiffOn ℝ n F W) {U : Set E}
    (hUW : ∀ x ∈ U, ∀ y, (x, ι y) ∈ W) :
    ContDiffOn ℝ n (fun x ↦ ∫ y, g y • F (x, ι y) ∂μ) U := by
  set U' : Set E := {x : E | ∀ y, (x, ι y) ∈ W}
  refine ContDiffOn.mono (s := U') ?_ hUW
  have hFy (y : α) : ContDiffOn ℝ n (fun x ↦ F (x, ι y)) U' :=
    hF.comp (contDiffOn_id.prodMk contDiffOn_const) fun x hx ↦ hx y
  exact contDiffOn_integral_smul_of_continuousOn_iteratedFDeriv (F := fun p ↦ F (p.1, ι p.2)) hg
    (isOpen_forall_prodMk_mem hι hW) hFy fun k hk ↦
      (hF.continuousOn_iteratedFDeriv_partial hW (by exact_mod_cast hk)).comp
        (continuous_fst.prodMk (hι.comp continuous_snd)).continuousOn fun p hp ↦ hp.1 p.2

/-! ### Parameters in a convex set

The parameter `x` now ranges over a convex set `s`, which need not be open, and the integrand is
only assumed to be `C^n` on a set `W ⊇ s × ι(α)` with unique derivatives. Derivatives are taken
within `s`. This is the setting of a closed half-ball, the image of a boundary chart. -/

section Convex

variable {s : Set E}

end Convex

end CompactParameter

/-! ### Integrals of continuous spatial jets

The compact parameter space in this section has only a topology. Joint continuity of
every spatial derivative and smoothness of each slice allow differentiation under
the integral at every order.
-/

section ContinuousJets

open Filter Set Topology

variable {Y H F : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure Y} [IsFiniteMeasure μ]
  {f : Y → H → F} {s : Set H} (hs : IsOpen s)
  (hf : ∀ y, ContDiffOn ℝ ∞ (f y) s)
  (hjets : ∀ k : ℕ,
    ContinuousOn (fun p : Y × H ↦ iteratedFDeriv ℝ k (f p.1) p.2) (univ ×ˢ s))

include hs hf hjets

end ContinuousJets

end TauCeti
