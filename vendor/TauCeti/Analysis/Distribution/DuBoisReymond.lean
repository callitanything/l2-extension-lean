/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/DuBoisReymond.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Distribution.TestFunction
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The du Bois-Reymond lemma on an interval

A function on an open interval whose distributional derivative vanishes is constant. Concretely,
if `f : ℝ → F` is locally integrable on `Ioo a b` and

`∫ x, deriv ψ x • f x = 0`

for every smooth `ψ : ℝ → ℝ` with `tsupport ψ ⊆ Ioo a b`, then `f` is almost everywhere equal to a
constant on `Ioo a b`, and constant there if it is continuous on `Ioo a b`. This is the
one-variable **du Bois-Reymond lemma**, the derivative form of the fundamental lemma of the
calculus of variations, whose zeroth-order form is Mathlib's
`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`.

The reduction to the zeroth-order lemma is the classical one. Fix a test function `ρ` on the
interval with total integral `1`. For a test function `g`, the function `g - (∫ g) ρ` has total
integral zero, so its primitive `ψ` is again a test function on the interval, with `deriv ψ = g -
(∫ g) ρ`; the hypothesis applied to `ψ` gives `∫ g • f = (∫ g) • ∫ ρ • f`, that is
`∫ g • (f - c) = 0` for the constant `c = ∫ ρ • f`. Hence `f = c` almost everywhere on the
interval, and everywhere if `f` is continuous.

The one-sided version says that a continuous real function whose distributional derivative is
nonnegative is monotone: if `∫ x, deriv ψ x * f x ≤ 0` for every nonnegative test function `ψ` on
the interval, then `f` is monotone there. For `x ≤ y` in the interval, take `ψ` to be the
difference of the primitives of two copies of a narrow bump of integral one, centred at `x` and at
`y`; then `ψ ≥ 0`, and `∫ ψ' f` is the difference of the averages of `f` against the two bumps,
which are close to `f x` and `f y` by continuity.

## Main declarations

* `MeasureTheory.LocallyIntegrableOn.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero`:
  **the du Bois-Reymond lemma**.
* `ContinuousOn.exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero`: its form for continuous
  functions.
* `LocallyIntegrableOn.exists_ae_eq_exp_smul_Ioo_of_integral_deriv_add_mul_smul_eq_zero`, in the
  namespace `MeasureTheory`: distributional solutions of `f' = c f` on an interval are
  `e^{c x} • v`.
* `LocallyIntegrableOn.exists_ae_eq_exp_smul_Ioi_of_integral_deriv_add_mul_smul_eq_zero`, in the
  namespace `MeasureTheory`: distributional solutions of `f' = c f` on a half-line `(a, ∞)` are
  `e^{c x} • v`.
* `MeasureTheory.LocallyIntegrable.exists_ae_eq_exp_smul_of_integral_deriv_add_mul_smul_eq_zero`:
  distributional solutions of `A' = λ A` on the line are `e^{λ x} • v`.
* `MeasureTheory.LocallyIntegrable.ae_eq_zero_of_integral_deriv_add_mul_smul_eq_zero`: a locally
  integrable distributional solution of `A' = λ A` on the line, `λ ≠ 0`, with uniformly bounded
  integrals of `‖A‖` over unit intervals vanishes.
* `ContinuousOn.eqOn_zero_Icc_of_integral_smul_eq_zero` and
  `ContinuousOn.contDiffOn_one_Icc_of_integral_deriv_smul_add_eq_zero`: closed-interval vanishing
  and `C¹` regularity from test-function interval integrals on `(a, b)`.
* `ContinuousOn.monotoneOn_of_integral_deriv_mul_nonpos`: a continuous function with nonnegative
  distributional derivative is monotone.
* `TauCeti.ae_eq_setIntegral_sub_smul_of_forall_setIntegral_deriv_deriv_smul_eq`: a weak solution
  of `a'' = b` on `[t₀, T]` with zero Cauchy data at `t₀` satisfies
  `a(t) = ∫_{(t₀,t]} (t - s) b(s) ds` for almost every `t ∈ [t₀, T]`.

## Second-order equations with Cauchy data

A function `a` integrable on `[t₀, T]` solves `a'' = b` with `a(t₀) = a'(t₀) = 0` weakly when
`∫_{[t₀,T]} θ'' a = ∫_{[t₀,T]} θ b` for every smooth `θ` with `θ(T) = θ'(T) = 0`:
integrating by parts twice, the boundary terms at `T` vanish with `θ`, and those at `t₀` with the
Cauchy data. Then `a(t) = ∫_{(t₀,t]} (t - s) b(s) ds` almost everywhere. Every smooth `g` is
`θ''` for the smooth second primitive `θ(t) = ∫_t^T (s - t) g(s) ds`
(`ContDiff.contDiff_integral_sub_smul`), and Fubini's theorem on the triangle
`t₀ ≤ t ≤ s ≤ T` turns `∫ θ b` into `∫ g A` with `A(s) = ∫_{(t₀,s]} (s - t) b(t) dt`
(`TauCeti.setIntegral_integral_sub_smul_smul_eq`). So `∫ g (a - A) = 0` for every test function
`g` on `(t₀, T)`, and the zeroth-order lemma applies.
-/

public section

namespace MeasureTheory.LocallyIntegrableOn

open Set Filter
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The du Bois-Reymond lemma.** A function locally integrable on an open interval whose
pairing with the derivative of every test function on the interval vanishes,
`∫ x, deriv ψ x • f x = 0`, is almost everywhere equal to a constant on the interval. -/
theorem exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero
    {a b : ℝ} {f : ℝ → F} (hf : LocallyIntegrableOn f (Ioo a b))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b → ∫ x, deriv ψ x • f x = 0) :
    ∃ c : F, f =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ c := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨0, by simp [Ioo_eq_empty (not_lt.mpr hba), EventuallyEq]⟩
  -- A test function `g` on the interval pairs integrably with `f`.
  have hint : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo a b →
      Integrable fun x ↦ g x • f x := fun g hg hgc hgs ↦
    TestFunction.integrable_smul (Ω := ⟨Ioo a b, isOpen_Ioo⟩) ⟨g, hg, hgc, hgs⟩ hf
  obtain ⟨ρ, hρs, -, hρint⟩ := TestFunction.exists_nonneg_integral_eq_one
    (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (n := ⊤) (μ := (volume : Measure ℝ))
    isOpen_Ioo (nonempty_Ioo.mpr hab) Subset.rfl
  refine ⟨∫ x, ρ x • f x, ?_⟩
  -- Every test function on the interval is orthogonal to `f - c`.
  have key : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo a b →
      ∫ x, g x • (f x - ∫ y, ρ y • f y) = 0 := by
    intro g hg hgc hgs
    have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
    obtain ⟨ψ, hψ, hψs, hψd⟩ :=
      hg.exists_contDiff_deriv_eq_sub_integral_mul hgs ρ.contDiff hρs hρint
    have h0 := h ψ hψ hψs
    rw [hψd] at h0
    simp only [sub_smul, mul_smul] at h0
    have hρf : Integrable fun x ↦ (∫ y, g y) • ρ x • f x :=
      (ρ.integrable_smul hf).smul _
    rw [integral_sub (hint g hg hgc hgs) hρf, MeasureTheory.integral_smul, sub_eq_zero] at h0
    simp only [smul_sub]
    rw [integral_sub (hint g hg hgc hgs) (hgi.smul_const _), _root_.integral_smul_const, h0,
      sub_self]
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hf.sub (locallyIntegrableOn_const _)) key
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mpr hae] with x hx
  exact sub_eq_zero.mp hx

end MeasureTheory.LocallyIntegrableOn

namespace TauCeti

open MeasureTheory Set Filter
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

end TauCeti

namespace MeasureTheory.LocallyIntegrableOn

open Set Filter
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory.LocallyIntegrable

open Set Filter
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

end MeasureTheory.LocallyIntegrable

namespace TauCeti

open MeasureTheory Set Filter Topology _root_.intervalIntegral
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The du Bois-Reymond lemma** for continuous functions. A function continuous on an open
interval whose pairing with the derivative of every test function on the interval vanishes,
`∫ x, deriv ψ x • f x = 0`, is constant on the interval. -/
theorem _root_.ContinuousOn.exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero {a b : ℝ}
    {f : ℝ → F} (hf : ContinuousOn f (Ioo a b))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b → ∫ x, deriv ψ x • f x = 0) :
    ∃ c : F, EqOn f (fun _ ↦ c) (Ioo a b) := by
  have hf' := hf.locallyIntegrableOn (μ := volume) measurableSet_Ioo
  obtain ⟨c, hc⟩ := hf'.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero h
  exact ⟨c, Measure.eqOn_open_of_ae_eq hc isOpen_Ioo hf continuousOn_const⟩

/-! ### Second-order equations with Cauchy data at the left endpoint -/

section CauchyData

open MeasureTheory Set Filter Topology _root_.intervalIntegral
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

end CauchyData

end TauCeti
