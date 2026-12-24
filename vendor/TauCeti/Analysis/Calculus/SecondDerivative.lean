/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/SecondDerivative.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Holder

/-!
# The second derivative as a derivative

The second derivative `fderiv 𝕜 (fderiv 𝕜 g) x` of a map between normed spaces is, by definition,
the derivative at `x` of the map `fderiv 𝕜 g`. Mathlib supplies the differentiability of
`fderiv 𝕜 g` at a twice continuously differentiable point through `ContDiffAt.fderiv_right`; this
file packages that into the single `HasFDerivAt` statement that second-order arguments use, so
that the identification is made once rather than at each use, and records the continuity of the
second derivative at such a point.

An invertible second derivative therefore lets the differential avoid any prescribed value `c`
on some punctured neighbourhood of the point, the neighbourhood being allowed to depend on `c`.
That fixed-value avoidance is the local rigidity behind the isolation of nondegenerate critical
points, and it asks nothing of the value taken.

The file also records that on an open set the second directional derivative
`x ↦ D(Dg(·) v)(x) v` of a `C²` map is continuous, and the second-order chain rule
`D²(f ∘ φ)(v, w) = D²f(Dφ v, Dφ w) + Df(D²φ(v, w))`. At a point where the differential of the outer
function vanishes the first-order term drops out, so the second derivative of a composition is the
second derivative of the outer function evaluated on the images of the differential of the inner
one, i.e. the second derivative transforms as a bilinear form. The second derivative of a
separated sum `φ ∘ Prod.fst + ψ ∘ Prod.snd` on a product is the block-diagonal map built from the
second derivatives of the summands, and the second derivative of a separated sum
`z ↦ ∑ i, φ i (z i)` of functions of one variable on `ι → 𝕜` is diagonal, while the second
partial derivative of a separated product `z ↦ ∏ i, φ i (z i)` in its `i`-th variable replaces the
factor `φ i` by its second derivative. Finally, the
second derivative of a directional derivative
`y ↦ Dg(y) v` is the third derivative of `g` evaluated at `v`, and differentiating the symmetry
of the second derivative shows that the third derivative is symmetric in its last two
directions. Contracting a second derivative with an antisymmetric matrix gives zero, and so does
the double divergence `∑ᵢⱼ ∂ᵢ∂ⱼ Kᵢⱼ` of an antisymmetric matrix field. The file also gives the
second-order product rule for scalar-valued maps, together
with a form valid at every point when both factors are `C²` on an open set containing the support
of one of them (a cutoff), the second-order chain rule through a function of one variable, and
the comparison of second derivatives over a field and over a larger field. Along a curve the
second-order chain rule reads `(f ∘ γ)'' = D²f(γ', γ') + Df(γ'')`, so a line along which a map is
affine is isotropic for its second derivative. For scalar-valued `f` and `φ`, post-composition
with `φ` preserves vanishing of the differential when `φ′ ≠ 0`; at a point where `Df = 0`, it
multiplies the second derivative by `φ′`. These derivative identities are independent of the
Morse-theoretic definitions that use them.

## Main results

* `ContDiffAt.hasFDerivAt_fderiv`: at a twice continuously differentiable point,
  `fderiv 𝕜 g` is differentiable, with derivative the second derivative of `g`.
* `ContDiffAt.hasFDerivAt_fderiv_apply`: at a twice continuously differentiable point, the
  directional derivative `y ↦ Dg(y) v` has derivative `u ↦ D²g(x)(u, v)`.
* `ContDiffOn.continuousOn_fderiv_fderiv_apply`: on an open set, the second directional
  derivative of a `C²` map in a fixed direction is continuous.
* `ContDiff.continuous_fderiv_fderiv_apply`: the second derivative of a `C^n` map, `2 ≤ n`, in
  two fixed directions is continuous.
* `TauCeti.fderiv_sum_comp_fderiv_apply`: the derivative of `y ↦ ∑ᵢ Lᵢ (Dω(y) bᵢ)` for fixed
  continuous linear maps `Lᵢ`, where the derivative of `ω` is differentiable.
* `TauCeti.fderiv_sum_comp_smul_fderiv_add_mul_fderiv_smul_apply`: the product rule for frame
  sums `y ↦ ∑ᵢ Lᵢ (c ∂ᵢφ(y) + t ∂ᵢf(y) φ(y))`, the shape of the summands of Witten's operators.
* `ContDiffOn.hasFDerivWithinAt_fderiv_and_fderiv_fderiv`: the first and second derivatives of a
  map that is `C²` on an open set `U ⊇ s`, as derivatives within `s`.
* `TauCeti.fderiv_fderiv_of_notMem_tsupport`: the second derivative vanishes off the support.
* `TauCeti.eventually_fderiv_ne`: where the second derivative is invertible, the differential
  avoids any prescribed value on a punctured neighbourhood of the point.
* `TauCeti.fderiv_fderiv_comp_apply`: the second-order chain rule for `C²` maps.
* `TauCeti.fderiv_fderiv_comp`: the second-order chain rule as an identity of bilinear maps.
* `TauCeti.fderiv_fderiv_comp_apply_of_fderiv_eq_zero`: for `C²` maps, where the differential of
  the outer function vanishes, the second derivative of a composition is the pullback of the
  second derivative along the differential of the inner function.
* `TauCeti.fderiv_fderiv_slice_right_apply`: the second derivative of the restriction of a map on
  a product to a fibre is its second derivative on fibre directions.
* `TauCeti.contDiffAt_fderiv_fderiv_slice_right`: the fibre second derivatives of a `C^{n+2}`
  map on a product form a `C^n` family over the base.
* `TauCeti.eventually_isInvertible_fderiv_fderiv_slice_right`: if the fibre second derivative
  of a `C²` map on a product is invertible over `a`, it is invertible over every point near `a`.
* `TauCeti.fderiv_fderiv_apply_inl_eq_zero`: along a critical zero section of a map on a
  product, the second derivative vanishes on base directions.
* `TauCeti.fderiv_fderiv_comp_fst_add_comp_snd`: the second derivative of a separated sum on a
  product is block diagonal.
* `TauCeti.fderiv_fderiv_sum_comp_eval_apply`: the second derivative of a separated sum of
  functions of one variable is diagonal.
* `TauCeti.fderiv_fderiv_prod_comp_eval_apply_single_single`: the second partial derivatives of
  a separated product `z ↦ ∏ k, φ k (z k)`, in any two of its variables.
* `TauCeti.fderiv_fderiv_prod_comp_eval_apply_single_single_self`: twice in its `i`-th variable
  the product replaces `φ i` by `φ i''`.
* `TauCeti.fderiv_fderiv_fderiv_apply`: the second derivative of a directional derivative of a
  `C³` map is its third derivative.
* `TauCeti.fderiv_fderiv_apply_comm`: mixed directional derivatives of a `C²` map commute.
* `TauCeti.sum_sum_smul_fderiv_fderiv_apply_eq_zero_of_transpose_eq_neg`: contracting the second
  derivative of a `C²` map with an antisymmetric matrix gives zero.
* `TauCeti.sum_fderiv_sum_fderiv_apply_eq_zero_of_transpose_eq_neg`: the double divergence
  `∑ᵢⱼ ∂ᵢ∂ⱼ Kᵢⱼ` of a `C²` antisymmetric matrix field vanishes.
* `TauCeti.eqOn_sum_sum_smul_fderiv_fderiv_apply`: the operator `∑ᵢⱼ aᵢⱼ D²g(vᵢ, vⱼ)` only sees
  the coefficients where the second derivative of `g` is nonzero.
* `TauCeti.fderiv_fderiv_fderiv_apply_comm`: the third derivative of a sufficiently smooth map is
  symmetric in its last two directions.
* `TauCeti.fderiv_sum_fderiv_fderiv_apply`: the derivative of a trace `∑ᵢ D²g(uᵢ, uᵢ)` of the
  second derivative is the same trace of the second derivative of the directional derivative.
* `TauCeti.contDiffAt_const_smul_of_imp`: a constant multiple `c • u` is `Cⁿ` at `x` when
  `u` is, or when `c = 0`.
* `TauCeti.fderiv_fderiv_const_smul`: the second derivative of a constant multiple.
* `TauCeti.fderiv_fderiv_comp_add_right`: the second derivative of a translate is the translate
  of the second derivative.
* `TauCeti.fderiv_fderiv_smul_const_apply`: the second derivative of `y ↦ P y • v` is that of the
  scalar function `P`, times `v`.
* `TauCeti.fderiv_fderiv_sub_clm`: subtracting a continuous linear map does not change the second
  derivative.
* `TauCeti.fderiv_fderiv_add`, `TauCeti.fderiv_fderiv_sum`, `TauCeti.fderiv_fderiv_sub`,
  `TauCeti.fderiv_fderiv_fderiv_add`, `TauCeti.fderiv_fderiv_fderiv_sub` and
  `TauCeti.fderiv_fderiv_fderiv_const_smul`: the second and third derivatives of sums, finite sums,
  differences and constant multiples.
* `ContinuousLinearMap.fderiv_fderiv` and `ContinuousLinearMap.fderiv_fderiv_fderiv`: the second
  and third derivatives of a continuous linear map vanish.
* `ContinuousLinearMap.fderiv_fderiv_comp_apply`: the second derivative of `y ↦ L (φ y)` is `L`
  applied to that of `φ`.
* `TauCeti.fderiv_fderiv_smul_apply`: the second-order product rule for a scalar multiple, with
  `TauCeti.fderiv_fderiv_fun_smul_apply` its form for `fun y ↦ f y • g y`, and
  `TauCeti.fderiv_fderiv_mul_apply` (and `TauCeti.fderiv_fderiv_fun_mul_apply`) its case of a
  product of maps into a commutative algebra.
* `ContinuousLinearMap.fderiv_fderiv_fderiv_pow_three_apply`: the third derivative of the cube of
  a linear functional.
* `TauCeti.sum_mul_fderiv_apply_eq_zero_of_sum_sq_eventuallyEq_const` and
  `TauCeti.sum_mul_fderiv_fderiv_apply_add_fderiv_apply_mul_eq_zero_of_sum_sq_eventuallyEq_const`:
  the first and second derivatives of a partition of unity by squares, `∑ₐ Jₐ²` constant.
* `TauCeti.fderiv_fderiv_mul_apply_of_tsupport_subset`: the second-order product rule with a
  cutoff, at every point; `TauCeti.fderiv_fderiv_mul_apply_of_mem_or_notMem_tsupport` is its
  pointwise form, at points where both factors are `C²` or outside the support of the cutoff.
* `TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv`: in one variable the second derivative is
  the second iterated derivative, and `TauCeti.fderiv_fderiv_fderiv_apply_eq_smul_iteratedDeriv`
  is the same statement for the third derivative.
* `TauCeti.isInvertible_fderiv_fderiv_iff_iteratedDeriv_two_ne_zero`: in one variable the second
  derivative is invertible exactly when the second iterated derivative is nonzero.
  `TauCeti.isInvertible_fderiv_fderiv_iff_deriv_deriv_ne_zero` is the same criterion for the
  iterated `deriv`.
* `TauCeti.fderiv_scalar_comp_eq_zero_iff`: post-composition with a scalar function whose
  derivative is nonzero preserves vanishing of the differential.
* `TauCeti.fderiv_fderiv_scalar_comp_apply`: the second-order chain rule through a function of
  one variable.
* `TauCeti.fderiv_fderiv_scalar_comp_of_fderiv_eq_zero`: where the inner differential vanishes,
  scalar post-composition multiplies the second derivative by the outer derivative.
* `TauCeti.iteratedDeriv_two_comp`: the second derivative of a map along a curve.
* `TauCeti.fderiv_fderiv_apply_self_eq_zero_of_eventually_eq_add_smul`: a line along which a map
  is affine is isotropic for its second derivative.
* `ContDiffAt.fderiv_fderiv_restrictScalars_apply`: the second derivative of a map which is `C²`
  over a larger field does not depend on the field.
* `TauCeti.fderiv_fderiv_re_apply`: the real second derivative of the real part of a holomorphic
  function is the real part of its complex second derivative.
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Negating a map negates its second derivative, including at points where the totalized
first or second derivative is zero because differentiability fails. -/
theorem fderiv_fderiv_neg {f : E → F} {x : E} :
    fderiv 𝕜 (fderiv 𝕜 (-f)) x = -fderiv 𝕜 (fderiv 𝕜 f) x := by
  have hneg : fderiv 𝕜 (-f) = -fderiv 𝕜 f := funext fun _ ↦ fderiv_neg
  rw [hneg, fderiv_neg]

/-- At a twice continuously differentiable point, `fderiv 𝕜 g` is differentiable, with derivative
the second derivative of `g`. -/
theorem _root_.ContDiffAt.hasFDerivAt_fderiv {n : WithTop ℕ∞} {g : E → F} {x : E}
    (h : ContDiffAt 𝕜 n g x) (hn : 2 ≤ n) :
    HasFDerivAt (fderiv 𝕜 g) (fderiv 𝕜 (fderiv 𝕜 g) x) x :=
  ((h.fderiv_right (m := 1) (by exact_mod_cast hn)).differentiableAt one_ne_zero).hasFDerivAt

/-- At a twice continuously differentiable point, the directional derivative `y ↦ Dg(y) v` is
differentiable, with derivative `u ↦ D²g(x)(u, v)`. -/
theorem _root_.ContDiffAt.hasFDerivAt_fderiv_apply {n : WithTop ℕ∞} {g : E → F} {x : E}
    (h : ContDiffAt 𝕜 n g x) (hn : 2 ≤ n) (v : E) :
    HasFDerivAt (fun y ↦ fderiv 𝕜 g y v) ((fderiv 𝕜 (fderiv 𝕜 g) x).flip v) x :=
  (ContinuousLinearMap.apply 𝕜 F v).hasFDerivAt.comp x (h.hasFDerivAt_fderiv hn)

/-- On an open set `s`, the second directional derivative `x ↦ D(Dg(·) v)(x) v` of a `C²` map `g`
in a fixed direction `v` is continuous. -/
theorem _root_.ContDiffOn.continuousOn_fderiv_fderiv_apply {g : E → F} {s : Set E}
    (hg : ContDiffOn 𝕜 2 g s) (hs : IsOpen s) (v : E) :
    ContinuousOn (fun x ↦ fderiv 𝕜 (fun y ↦ fderiv 𝕜 g y v) x v) s :=
  (((hg.fderiv_of_isOpen hs (by norm_num)).clm_apply contDiffOn_const).continuousOn_fderiv_of_isOpen
    hs le_rfl).clm_apply continuousOn_const

/-- **The second-order chain rule.** If `f` is `C²` at `φ b` and `φ` is `C²` at `b`, then the
second derivative of `f ∘ φ` at `b` is `D²f(φ b)(Dφ v, Dφ w) + Df(φ b)(D²φ(v, w))`. -/
theorem fderiv_fderiv_comp_apply {f : E → G} {φ : F → E} {b : F}
    (hf : ContDiffAt 𝕜 2 f (φ b)) (hφ : ContDiffAt 𝕜 2 φ b) (v w : F) :
    fderiv 𝕜 (fderiv 𝕜 (f ∘ φ)) b v w =
      fderiv 𝕜 (fderiv 𝕜 f) (φ b) (fderiv 𝕜 φ b v) (fderiv 𝕜 φ b w) +
        fderiv 𝕜 f (φ b) (fderiv 𝕜 (fderiv 𝕜 φ) b v w) := by
  have hf1 : HasFDerivAt (fderiv 𝕜 f) (fderiv 𝕜 (fderiv 𝕜 f) (φ b)) (φ b) :=
    ContDiffAt.hasFDerivAt_fderiv hf le_rfl
  have hφ1 : HasFDerivAt (fderiv 𝕜 φ) (fderiv 𝕜 (fderiv 𝕜 φ) b) b :=
    ContDiffAt.hasFDerivAt_fderiv hφ le_rfl
  have hφ0 : HasFDerivAt φ (fderiv 𝕜 φ b) b := (hφ.differentiableAt (by norm_num)).hasFDerivAt
  have hA : HasFDerivAt (fun y ↦ fderiv 𝕜 f (φ y))
      ((fderiv 𝕜 (fderiv 𝕜 f) (φ b)).comp (fderiv 𝕜 φ b)) b := hf1.comp b hφ0
  have hev : ∀ᶠ y in 𝓝 b, fderiv 𝕜 (f ∘ φ) y = (fderiv 𝕜 f (φ y)).comp (fderiv 𝕜 φ y) := by
    have h1 : ∀ᶠ y in 𝓝 b, DifferentiableAt 𝕜 φ y :=
      ((hφ.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hy ↦
        hy.differentiableAt one_ne_zero
    have h2 : ∀ᶠ y in 𝓝 b, DifferentiableAt 𝕜 f (φ y) :=
      hφ.continuousAt.eventually
        (((hf.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hy ↦
          hy.differentiableAt one_ne_zero)
    filter_upwards [h1, h2] with y hy1 hy2 using fderiv_comp (x := y) hy2 hy1
  rw [((hA.clm_comp hφ1).congr_of_eventuallyEq hev).fderiv]
  simp [add_comm]

section SumCompEval

variable {ι : Type*} [Fintype ι] {φ : ι → 𝕜 → 𝕜} {y : ι → 𝕜}

end SumCompEval

section ProdCompEval

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : ι → 𝕜 → 𝕜} {y : ι → 𝕜}

end ProdCompEval

/-- The second derivative of a constant multiple `c • g` is `c` times the second derivative of
`g`. No regularity is needed. -/
theorem fderiv_fderiv_const_smul (c : 𝕜) (g : E → F) (x : E) :
    fderiv 𝕜 (fderiv 𝕜 (c • g)) x = c • fderiv 𝕜 (fderiv 𝕜 g) x := by
  rw [fderiv_const_smul_field, fderiv_const_smul_field (𝕜 := 𝕜) (f := fderiv 𝕜 g), Pi.smul_apply]

/-- The second derivative of a sum of maps that are `C²` at `x` is the sum of their second
derivatives. -/
theorem fderiv_fderiv_add {u w : E → F} {x : E} (hu : ContDiffAt 𝕜 2 u x)
    (hw : ContDiffAt 𝕜 2 w x) :
    fderiv 𝕜 (fderiv 𝕜 (u + w)) x = fderiv 𝕜 (fderiv 𝕜 u) x + fderiv 𝕜 (fderiv 𝕜 w) x := by
  have h : fderiv 𝕜 (u + w) =ᶠ[𝓝 x] fderiv 𝕜 u + fderiv 𝕜 w := by
    filter_upwards [hu.eventually (by simp), hw.eventually (by simp)] with y huy hwy
    exact fderiv_add (huy.differentiableAt (by simp)) (hwy.differentiableAt (by simp))
  rw [h.fderiv_eq, fderiv_add (hu.hasFDerivAt_fderiv le_rfl).differentiableAt
    (hw.hasFDerivAt_fderiv le_rfl).differentiableAt]

/-- **The second-order product rule for a scalar multiple.** For a map `f` into a normed algebra
`𝕜'` and a map `g` into a `𝕜'`-module which are `C²` at `x`,
`D²(f • g)(v, w) = f D²g(v, w) + D²f(v, w) g + Df(v) Dg(w) + Df(w) Dg(v)`. -/
@[to_fun fderiv_fderiv_fun_smul_apply]
theorem fderiv_fderiv_smul_apply {𝕜' : Type*} [NormedRing 𝕜'] [NormedAlgebra 𝕜 𝕜'] [Module 𝕜' F]
    [IsBoundedSMul 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {f : E → 𝕜'} {g : E → F} {x : E}
    (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g x) (v w : E) :
    fderiv 𝕜 (fderiv 𝕜 (f • g)) x v w =
      f x • fderiv 𝕜 (fderiv 𝕜 g) x v w + fderiv 𝕜 (fderiv 𝕜 f) x v w • g x +
        fderiv 𝕜 f x v • fderiv 𝕜 g x w + fderiv 𝕜 f x w • fderiv 𝕜 g x v := by
  have hev : (fun y ↦ fderiv 𝕜 (f • g) y w) =ᶠ[𝓝 x]
      fun y ↦ f y • fderiv 𝕜 g y w + fderiv 𝕜 f y w • g y := by
    filter_upwards [(hf.of_le (m := 1) (by norm_num)).eventually (by simp),
      (hg.of_le (m := 1) (by norm_num)).eventually (by simp)] with y hfy hgy
    simp [fderiv_smul (hfy.differentiableAt one_ne_zero) (hgy.differentiableAt one_ne_zero)]
  have hfx := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hgx := (hg.differentiableAt (by norm_num)).hasFDerivAt
  rw [← fderiv_clm_apply_const_apply ((hf.smul hg).hasFDerivAt_fderiv le_rfl).differentiableAt w v,
    (((hfx.fun_smul (hg.hasFDerivAt_fderiv_apply le_rfl w)).add
      ((hf.hasFDerivAt_fderiv_apply le_rfl w).fun_smul hgx)).congr_of_eventuallyEq hev).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply]
  abel

/-- **The second-order product rule.** For maps `f` and `g` into a normed commutative algebra
which are `C²` at `x`,
`D²(f g)(v, w) = f D²g(v, w) + g D²f(v, w) + Df(v) Dg(w) + Dg(v) Df(w)`. This is the case
`𝕜' = F` of `TauCeti.fderiv_fderiv_smul_apply`. -/
@[to_fun fderiv_fderiv_fun_mul_apply]
theorem fderiv_fderiv_mul_apply {𝔸' : Type*} [NormedCommRing 𝔸'] [NormedAlgebra 𝕜 𝔸']
    {f g : E → 𝔸'} {x : E} (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g x) (v w : E) :
    fderiv 𝕜 (fderiv 𝕜 (f * g)) x v w =
      f x * fderiv 𝕜 (fderiv 𝕜 g) x v w + g x * fderiv 𝕜 (fderiv 𝕜 f) x v w +
        fderiv 𝕜 f x v * fderiv 𝕜 g x w + fderiv 𝕜 g x v * fderiv 𝕜 f x w := by
  simp_rw [Pi.mul_def, ← smul_eq_mul, fderiv_fderiv_fun_smul_apply hf hg v w, smul_eq_mul]
  ring

/-- The second derivative of a function of one variable is its second iterated derivative:
`D²φ(t)(a, b) = (a b) • φ''(t)`. -/
theorem fderiv_fderiv_apply_eq_smul_iteratedDeriv (φ : 𝕜 → F) (t a b : 𝕜) :
    fderiv 𝕜 (fderiv 𝕜 φ) t a b = (a * b) • iteratedDeriv 2 φ t := by
  have h := iteratedFDeriv_two_apply (𝕜 := 𝕜) φ t ![a, b]
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at h
  simpa [Fin.prod_univ_two] using h.symm

/-- **The second-order chain rule through a scalar.** If `f : E → 𝕜` is `C²` at `x` and
`φ : 𝕜 → F` is `C²` at `f x`, then
`D²(φ ∘ f)(v, w) = (Df(v) Df(w)) • φ''(f x) + D²f(v, w) • φ'(f x)`. -/
theorem fderiv_fderiv_scalar_comp_apply {f : E → 𝕜} {φ : 𝕜 → F} {x : E}
    (hφ : ContDiffAt 𝕜 2 φ (f x)) (hf : ContDiffAt 𝕜 2 f x) (v w : E) :
    fderiv 𝕜 (fderiv 𝕜 (φ ∘ f)) x v w =
      (fderiv 𝕜 f x v * fderiv 𝕜 f x w) • iteratedDeriv 2 φ (f x) +
        fderiv 𝕜 (fderiv 𝕜 f) x v w • deriv φ (f x) := by
  rw [fderiv_fderiv_comp_apply hφ hf, fderiv_fderiv_apply_eq_smul_iteratedDeriv,
    fderiv_eq_smul_deriv]

section RestrictScalars

variable {𝕜' E' F' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedSpace 𝕜' E'] [IsScalarTower 𝕜 𝕜' E']
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedSpace 𝕜' F'] [IsScalarTower 𝕜 𝕜' F']

/-- For a map which is `C²` over a larger field `𝕜'`, the second derivative over `𝕜` is the
second derivative over `𝕜'`. In particular, the real second derivative of a holomorphic map is
complex bilinear. -/
theorem _root_.ContDiffAt.fderiv_fderiv_restrictScalars_apply {g : E' → F'} {x : E'}
    (hg : ContDiffAt 𝕜' 2 g x) (v w : E') :
    fderiv 𝕜 (fderiv 𝕜 g) x v w = fderiv 𝕜' (fderiv 𝕜' g) x v w := by
  have h := congrArg (fun L ↦ L ![v, w]) (hg.restrictScalars_iteratedFDeriv (𝕜 := 𝕜))
  simpa [iteratedFDeriv_two_apply] using h.symm

end RestrictScalars

section Complex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {x : V}

/-- The real second derivative of the real part of a holomorphic function is the real part of its
complex second derivative. -/
theorem fderiv_fderiv_re_apply {g : V → ℂ} (hg : ContDiffAt ℂ 2 g x) (v w : V) :
    fderiv ℝ (fderiv ℝ fun z ↦ (g z).re) x v w = (fderiv ℂ (fderiv ℂ g) x v w).re := by
  have hre : ContDiffAt ℝ 2 Complex.re (g x) := Complex.reCLM.contDiff.contDiffAt
  have h := fderiv_fderiv_comp_apply hre (hg.restrict_scalars ℝ) v w
  have h1 : fderiv ℝ Complex.re = fun _ ↦ Complex.reCLM := funext fun _ ↦ Complex.reCLM.fderiv
  simp only [Function.comp_def] at h
  rw [h, h1, hg.fderiv_fderiv_restrictScalars_apply]
  simp

end Complex

end TauCeti

end
