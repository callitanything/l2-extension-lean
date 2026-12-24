/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/TestFunction/LineDeriv.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.Distribution.TestFunction.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Holder

/-!
# Directional derivatives of test functions

Mathlib equips the test functions `𝓓(Ω, F)` with the directional derivative `∂_{v}`. This file
evaluates it pointwise as the classical directional derivative, and shows that two directional
derivatives of a test function commute, `∂_{v} (∂_{w} φ) = ∂_{w} (∂_{v} φ)`, because the second
derivative of a smooth function is symmetric. Moving derivatives between the two sides of an
integration-by-parts identity uses exactly this, for instance to show that weak derivatives
commute. Summing over an orthonormal basis, the Laplacian of a test function commutes with every
directional derivative. Finally, a test function `φ` on `Ω` times a function `g` differentiable on
`Ω` obeys the classical product rule for its directional derivatives; with
`TestFunction.exists_coe_eq_smul_of_contDiffOn`, which makes `g φ` a test function, this is what
lets a weak derivative be tested against `g φ` when `g` is only smooth inside `Ω`. On a real inner
product space, the directional derivative of a scalar test function is the pairing with its
gradient. There, for `1 ≤ n`, the product of a scalar `C^n` test function on an open set `U` with a
function that is `C^n` on `U ∩ Ω`, and whose support meets that of the test function only inside
`Ω`, is a `C^n` test function on `Ω` whose gradient obeys the product rule. Mathlib defines `∂_{v}`
and the Laplacian only for smooth test functions, but `lineDerivCLM` for every pair of smoothness
indices; the statements about `lineDerivCLM`, the classical derivatives and the products are for
`C^n` test functions `𝓓^{n}(Ω, F)`, with `n` as large as they need.

## Main declarations

* `TestFunction.lineDerivOp_apply`: `∂_{v} φ` is the classical directional derivative of `φ`,
  and `TestFunction.hasLineDerivAt_lineDerivOp`: `φ` has line derivative `∂_{v} φ x` at `x`.
* `TestFunction.lineDerivOp_apply_eq_fderiv`, `TestFunction.coe_lineDerivOp_eq_fderiv`:
  `∂_{v} φ x = Dφ(x) v`.
* `TestFunction.tsupport_lineDerivOp_subset`: `∂_{v} φ` is supported in the support of `φ`.
* `TestFunction.lineDerivOp_eq_zero_iff`: in a nonzero direction, the derivative of a test
  function vanishes exactly when the test function does.
* `TestFunction.norm_iteratedFDeriv_lineDerivOp_le`: the derivatives of order at most `r` of
  `∂_{v} φ` are bounded by `‖v‖` times a bound on those of order at most `r + 1` of `φ`.
* `TestFunction.lineDerivOp_one_apply_eq_deriv`: on the real line, `∂_{1} φ` is the derivative
  of `φ`.
* `TestFunction.coe_iterate_lineDerivOp_one`: repeated derivatives on the real line agree with
  the iterates of the ordinary derivative.
* `TestFunction.im_lineDerivOp_ofReal_apply_ofReal`: in the plane, a derivative along a real
  direction of a complex test function real on the real axis is real there.
* `TestFunction.lineDeriv_eq_fderiv`: the classical directional derivative of a `C^n` test
  function, `1 ≤ n`, is its Fréchet derivative in that direction.
* `TestFunction.lineDerivCLM_postcompCLM`: directional derivatives commute with postcomposition
  by a continuous linear map.
* `TestFunction.iteratedLineDerivOp_postcompCLM`: so do iterated directional derivatives.
* `TestFunction.lineDerivCLM_lineDerivCLM_apply`: `∂_{v} (∂_{w} φ) x = D²φ(x) v w`, for a `C^n`
  test function `φ` differentiated through `C^k` and `C^l` test functions with `k + 1 ≤ n` and
  `l + 1 ≤ k`.
* `TestFunction.iteratedLineDerivOp_apply_eq_iteratedFDeriv`: an iterated directional derivative
  is the iterated Fréchet derivative evaluated on the directions.
* `TestFunction.lineDerivOp_comm` and `TestFunction.lineDeriv_lineDerivOp_comm`: directional
  derivatives of test functions commute.
* `TestFunction.lineDeriv_lineDerivOp_eq_fderiv_fderiv`: the classical directional derivative of
  `∂_{v} φ` in the direction `w` is `D²φ(x) v w`.
* `TestFunction.lineDerivOp_laplacianCLM`: the Laplacian of test functions commutes with
  directional derivatives.
* `TestFunction.lineDeriv_fun_smul_of_differentiableOn`: the product of a `C^n` test function on
  `Ω`, `1 ≤ n`, with a function differentiable on `Ω`, valued in a normed ring that is a real
  normed space and acts continuously, obeys the product rule.
* `TestFunction.sum_lineDerivCLM_lineDerivCLM_apply`: summing the second directional derivatives
  of a `C^n` test function along an orthonormal basis, taken through `C^k` and `C^l` test
  functions with `k + 1 ≤ n` and `l + 1 ≤ k`, evaluates pointwise to its classical Laplacian.
* `TestFunction.laplacianCLM_apply`: the test-function Laplacian agrees pointwise with the
  classical Laplacian.
* `TestFunction.integrable_laplacian_smul`: `x ↦ Δφ(x) • u x` is integrable for a `C^n` test
  function `φ` on `Ω` with `2 ≤ n` when `u` is locally integrable on `Ω`.
* `TestFunction.lineDerivCLM_apply_eq_inner`: `∂_{v} φ x = ⟪v, ∇φ x⟫` for a scalar `C^n` test
  function `φ`, with the derivative taken as a `C^k` test function, `k + 1 ≤ n`.
* `TauCeti.exists_testFunction_mul`: for a `C^n` test function `φ` on `U`, `1 ≤ n`, and `ζ` that
  is `C^n` on `U ∩ Ω` with `tsupport ζ ∩ tsupport φ ⊆ Ω`, the product `ζ φ` is a `C^n` test
  function on `Ω` with gradient `ζ ∇φ + φ ∇ζ`.
-/

public section

namespace TestFunction

open LineDeriv TopologicalSpace
open scoped ContDiff Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

/-- The underlying function of a directional derivative of a `C^n` test function, taken as a `C^k`
test function with `k + 1 ≤ n`, is its classical directional derivative. -/
@[simp]
theorem coe_lineDerivCLM {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] {n k : ℕ∞} (φ : 𝓓^{n}(Ω, F)) (hk : k + 1 ≤ n) (v : E) :
    ⇑(lineDerivCLM 𝕜 v φ : 𝓓^{k}(Ω, F)) = fun x ↦ lineDeriv ℝ (φ : E → F) x v :=
  funext fun _ ↦ lineDerivCLM_apply_of_le hk

/-- The classical directional derivative of a `C^n` test function with `1 ≤ n` is its Fréchet
derivative evaluated in that direction. -/
theorem lineDeriv_eq_fderiv {n : ℕ∞} (φ : 𝓓^{n}(Ω, F)) (hn : 1 ≤ n) (x v : E) :
    lineDeriv ℝ (φ : E → F) x v = fderiv ℝ (φ : E → F) x v :=
  (φ.contDiff.differentiable (mod_cast (zero_lt_one.trans_le hn).ne') x).lineDeriv_eq_fderiv

/-- Two classical directional derivatives of a `C^n` test function with `2 ≤ n` agree with its
iterated Fréchet derivatives evaluated in those directions. -/
theorem lineDeriv_lineDeriv_eq_fderiv_fderiv {n : ℕ∞} (φ : 𝓓^{n}(Ω, F)) (hn : 2 ≤ n)
    (v w x : E) :
    lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : E → F) y v) x w =
      fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → F) y v) x w := by
  simp_rw [φ.lineDeriv_eq_fderiv (one_le_two.trans hn)]
  exact (((φ.contDiff.fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 (one_add_one_eq_two.trans_le hn))).clm_apply
    contDiff_const).differentiable one_ne_zero x).lineDeriv_eq_fderiv

/-- Two directional derivatives of a `C^n` test function, taken through `C^k` and `C^l` test
functions with `k + 1 ≤ n` and `l + 1 ≤ k`, evaluate to its second Fréchet derivative:
`∂_{v} (∂_{w} φ) x = D²φ(x) v w`. -/
theorem lineDerivCLM_lineDerivCLM_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] {n k l : ℕ∞} (φ : 𝓓^{n}(Ω, F))
    (hk : k + 1 ≤ n) (hl : l + 1 ≤ k) (v w x : E) :
    (lineDerivCLM 𝕜 v (lineDerivCLM 𝕜 w φ : 𝓓^{k}(Ω, F)) : 𝓓^{l}(Ω, F)) x =
      fderiv ℝ (fderiv ℝ (φ : E → F)) x v w := by
  have hn : 2 ≤ n := by
    calc (2 : ℕ∞) = 1 + 1 := one_add_one_eq_two.symm
      _ ≤ k + 1 := add_le_add_left (le_add_self.trans hl) 1
      _ ≤ n := hk
  have hd : DifferentiableAt ℝ (fderiv ℝ (φ : E → F)) x :=
    (φ.contDiff.fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 (one_add_one_eq_two.trans_le hn))).differentiable one_ne_zero x
  rw [coe_lineDerivCLM _ hl, coe_lineDerivCLM φ hk]
  dsimp only
  rw [lineDeriv_lineDeriv_eq_fderiv_fderiv φ hn]
  simp [fderiv_clm_apply hd (differentiableAt_const _)]

/-! ### Multiplication by a function differentiable on `Ω` -/

end TestFunction

namespace TestFunction

open LineDeriv TopologicalSpace
open scoped Distributions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

open Laplacian in
/-- Summing the second directional derivatives of a `C^n` test function along an orthonormal basis,
taken through `C^k` and `C^l` test functions with `k + 1 ≤ n` and `l + 1 ≤ k`, evaluates pointwise
to its classical Laplacian. -/
theorem sum_lineDerivCLM_lineDerivCLM_apply {𝕜 ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] [Fintype ι] {n k l : ℕ∞}
    (φ : 𝓓^{n}(Ω, F)) (hk : k + 1 ≤ n) (hl : l + 1 ≤ k) (b : OrthonormalBasis ι ℝ E) (x : E) :
    (∑ i, (lineDerivCLM 𝕜 (b i) (lineDerivCLM 𝕜 (b i) φ : 𝓓^{k}(Ω, F)) : 𝓓^{l}(Ω, F))) x =
      Δ (φ : E → F) x := by
  simpa only [sum_apply, lineDerivCLM_lineDerivCLM_apply φ hk hl] using
    (TauCeti.laplacian_eq_sum_fderiv_fderiv_orthonormalBasis b (φ : E → F) x).symm

open MeasureTheory InnerProductSpace Laplacian in
/-- The Laplacian of a `C^n` test function on `Ω`, `2 ≤ n`, scales a function locally integrable on
`Ω` to a globally integrable one. -/
theorem integrable_laplacian_smul [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    {n : ℕ∞} (φ : 𝓓^{n}(Ω, ℝ)) (hn : 2 ≤ n) {u : E → F} (hu : LocallyIntegrableOn u Ω μ) :
    Integrable (fun x ↦ Δ (φ : E → ℝ) x • u x) μ := by
  let b := stdOrthonormalBasis ℝ E
  simpa only [φ.sum_lineDerivCLM_lineDerivCLM_apply (𝕜 := ℝ)
      (one_add_one_eq_two.trans_le hn) (zero_add 1).le b] using
    (∑ i, (lineDerivCLM ℝ (b i) (lineDerivCLM ℝ (b i) φ : 𝓓^{1}(Ω, ℝ)) :
      𝓓^{0}(Ω, ℝ))).integrable_smul hu

end TestFunction

namespace TestFunction

open TopologicalSpace
open scoped Distributions Gradient InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Ω : Opens E}

end TestFunction

namespace TauCeti

open TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Ω : Opens E}

end TauCeti
