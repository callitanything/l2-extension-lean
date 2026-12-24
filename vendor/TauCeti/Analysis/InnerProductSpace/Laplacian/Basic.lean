/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/Laplacian/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.InnerProductSpace.Trace.Continuous
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Module.Ball.Action
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Calculus and geometric invariance of the Laplacian

Mathlib's `Mathlib/Analysis/InnerProductSpace/Laplacian.lean` records that the Laplacian `Δ`
commutes with *left* composition by a continuous linear map or equivalence acting on the
*values* of a function (`ContDiffAt.laplacian_CLM_comp_left`, `laplacian_CLE_comp_left`).
This file supplies the complementary *right* composition, acting on the *domain* variable: the
geometric invariance of `Δ` under rigid motions and scalar homotheties of a Euclidean space:
affine isometry equivalences, with orthogonal changes of variable (linear isometry equivalences)
and translations as special cases, and affine homotheties with the expected quadratic scaling.

For an affine isometry equivalence `e : E ≃ᵃⁱ[ℝ] E'` and any `f : E' → F`,

`Δ (f ∘ e) = (Δ f) ∘ e`.

In particular, for a linear isometry equivalence `l : E ≃ₗᵢ[ℝ] E'`,

`Δ (f ∘ l) = (Δ f) ∘ l`,

and for a translation by `a : E`,

`Δ (fun y ↦ f (y + a)) = fun y ↦ (Δ f) (y + a)`.

Under a general continuous linear equivalence `e : E ≃L[ℝ] E'` the Laplacian is no longer
invariant: for an orthonormal basis `b` of `E`, `Δ (f ∘ e) x = ∑ᵢ D²f (e x) (e bᵢ, e bᵢ)`, a
second-order operator with constant coefficients applied to `f`. For the map of an invertible
square matrix `T` on `EuclideanSpace ℝ ι`, the coefficient matrix of that operator is `T Tᵀ`.

All of these identities hold with *no* differentiability hypothesis on `f`, because the underlying
`iteratedFDeriv` composition laws are unconditional (the iterated derivative is junk-valued off
the smooth locus, yet still transforms correctly under a linear change of variable). The harmonic
corollaries, where smoothness re-enters, live in the companion files
`TauCeti/Analysis/InnerProductSpace/Harmonic/Isometry.lean` and
`TauCeti/Analysis/InnerProductSpace/Harmonic/Dilation.lean`.

The file also records the characterization `laplacian_eq_traceL` of the Laplacian as the trace
`traceL` of the second Fréchet derivative and the base second-derivative computation
`laplacian_norm_sq` (`Δ ‖x‖² = 2 · dim E`), a reusable characteristic value of the Laplacian on
the squared norm, its chain-rule generalization `ContDiffAt.laplacian_comp_norm_sq` to radial
functions `x ↦ ρ (‖x‖²)` and its product form `ContDiffAt.laplacian_mul_comp_norm_sq`, the
Leibniz rules `ContDiffAt.laplacian_fun_mul` and `ContDiffAt.laplacian_fun_smul` for products
with a scalar function, the chain rule
`ContDiffAt.laplacian_comp` for a real function of a scalar function and its instance
`ContDiffAt.laplacian_log` for the logarithm of a nonvanishing function, the companion rule
`ContDiffAt.laplacian_norm_sq` for the squared norm of a vector-valued function, the commutation
`ContDiffAt.laplacian_fderiv` of the Laplacian with the derivative and its iterate
`ContDiff.laplacian_iteratedFDeriv`, and the locality
statement `tsupport_laplacian_subset` that `Δ f` vanishes wherever `f` vanishes identically.

## Main declarations

* `TauCeti.laplacian_comp_affineIsometryEquiv_right`: `Δ (f ∘ e) = (Δ f) ∘ e` for an
  affine isometry equivalence `e`.
* `TauCeti.laplacian_comp_linearIsometryEquiv_right`: `Δ (f ∘ l) = (Δ f) ∘ l` for an
  isometry `l`.
* `TauCeti.laplacian_comp_continuousLinearEquiv_right_apply`: for a general continuous linear
  equivalence `e`, `Δ (f ∘ e) x = ∑ᵢ D²f (e x) (e bᵢ, e bᵢ)` along an orthonormal basis `b`.
* `TauCeti.laplacian_comp_toEuclideanCLE_apply`: for an invertible matrix `T`, the Laplacian of
  `u ∘ T` is the constant-coefficient operator with matrix `T Tᵀ` applied to `u`.
* `TauCeti.laplacian_comp_ofLp_apply`: for a function `f` on the sup-normed `ι → ℝ` read on
  `EuclideanSpace ℝ ι` through `WithLp.ofLp`, the Laplacian is `∑ᵢ ∂ᵢ∂ᵢ f`.
* `TauCeti.laplacian_comp_add_right`: translation invariance of `Δ`.
* `TauCeti.laplacian_comp_sub_left`: invariance of `Δ` under the point reflection `y ↦ a - y`.
* `TauCeti.laplacian_comp_homothety_right`: `Δ` scales by `c ^ 2` under
  `AffineMap.homothety a c`.
* `TauCeti.laplacian_comp_smul_right`: the origin-centered homothety special case.
* `TauCeti.laplacian_smul_comp_smul_right`: the rescaling `c⁻² f(c ·)` has Laplacian
  `(Δ f)(c ·)`.
* `TauCeti.laplacian_eq_traceL`: the Laplacian as the trace `TauCeti.traceL` of the second
  Fréchet derivative (`TauCeti.traceL` and its API live in
  `TauCeti/Analysis/InnerProductSpace/Trace/Continuous.lean`).
* `TauCeti.laplacian_eq_traceL_iteratedFDeriv`: the same trace, as a continuous linear map
  of the second iterated Fréchet derivative.
* `TauCeti.laplacian_fun_sum`, `TauCeti.laplacian_sum`: the Laplacian of a finite sum of `C²`
  functions is the sum of their Laplacians.
* `ContinuousLinearMap.laplacian`: the Laplacian of a continuous linear map vanishes.
* `TauCeti.norm_laplacian_le`, `TauCeti.norm_laplacian_sub_laplacian_le`: the Laplacian and its
  differences are bounded by `dim E` times the second derivative and its differences;
  `TauCeti.norm_laplacian_le_norm_iteratedFDeriv_two` states the first bound with the second
  iterated derivative.
* `ContDiffOn.continuousOn_laplacian`: the Laplacian of a `C²` function on an open set is
  continuous there, `ContDiffAt.continuousAt_laplacian` its pointwise form and
  `ContDiff.continuous_laplacian` its global form.
* `TauCeti.laplacian_eq_sum_fderiv_fderiv_apply`: the Laplacian as the sum of the second
  directional derivatives along an orthonormal basis.
* `TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I`: its planar form in
  the orthonormal directions `1` and `I`.
* `OrthonormalBasis.norm_gradient_fderiv_sub_le_of_laplacian`: the gradient of `∂_{b₀} f` moves
  by at most `|Δf x - Δf y| + 2n D` when those of the `n` other `∂_{bᵢ} f` move by at most `D`.
* `ContDiffAt.laplacian_fderiv`, `ContDiff.laplacian_iteratedFDeriv`: `Δ (Df) = D (Δ f)` and
  `Δ (Dⁿ f) = Dⁿ (Δ f)`.
* `TauCeti.laplacian_norm_sq`: `Δ (fun x => ‖x‖ ^ 2) x = 2 * dim E`, the Laplacian of the
  squared norm.
* `TauCeti.laplacian_norm_sub_sq`: its translate, `Δ (fun x => ‖x - c‖ ^ 2) x = 2 * dim E`.
* `ContDiffAt.laplacian_comp_norm_sq`: the Laplacian of a radial function `x ↦ ρ (‖x‖ ^ 2)` is
  `4 ‖x‖² ρ'' (‖x‖²) + 2 (dim E) ρ' (‖x‖²)`.
* `ContDiffAt.laplacian_mul_comp_norm_sq`: the Laplacian of a product `h(x) ρ (‖x‖²)` of a scalar
  function and a radial function.
* `ContDiff.laplacian`: the Laplacian loses two derivatives at every regularity order.
* `ContDiffAt.laplacian_fun_mul_complex`: the planar product rule in directions `1` and `I`,
  for functions with values in a normed commutative `ℝ`-algebra such as `ℝ` or `ℂ`.
* `ContDiffAt.laplacian_fun_mul`: the Leibniz rule `Δ (f g) = f Δg + 2 ⟪∇f, ∇g⟫ + g Δf`.
* `ContDiffAt.laplacian_comp`: the chain rule `Δ (F ∘ q) = F''(q) ‖∇q‖² + F'(q) Δq` for a real
  function `F` of a scalar function `q`.
* `ContDiffAt.laplacian_log`: `Δ (log s) = Δs / s - ‖∇s‖² / s²` for a nonvanishing scalar
  function `s`.
* `ContDiffAt.laplacian_fun_smul`: its vector-valued form
  `Δ (f • g) = f • Δg + 2 Dg(∇f) + Δf • g`.
* `ContDiffAt.laplacian_norm_sq`: the Laplacian of a squared norm,
  `Δ ‖f‖² = 2 ∑ᵢ ‖Df (bᵢ)‖² + 2 ⟪f, Δf⟫` for an orthonormal basis `b`.
* `TauCeti.tsupport_laplacian_subset`: `tsupport (Δ f) ⊆ tsupport f`.
* `TauCeti.laplacian_of_notMem_tsupport`: the Laplacian vanishes off the topological support.
* `HasCompactSupport.laplacian`: the Laplacian of a compactly supported function is compactly
  supported.
-/

public section

namespace TauCeti

open Filter InnerProductSpace Laplacian Topology

variable
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Laplacian of a function is the trace of its second Fréchet derivative, expressed as the
continuous linear map `traceL` of `fderiv ℝ (fderiv ℝ f) x`. -/
theorem laplacian_eq_traceL (f : E → F) (x : E) :
    Δ f x = traceL (fderiv ℝ (fderiv ℝ f) x) := by
  rw [ContinuousLinearMap.traceL_apply, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The Laplacian of a continuous linear map vanishes: its derivative is constant. -/
@[simp]
theorem _root_.ContinuousLinearMap.laplacian (L : E →L[ℝ] F) : Δ (L : E → F) = 0 := by
  funext x
  rw [laplacian_eq_traceL, show fderiv ℝ (L : E → F) = fun _ ↦ L from funext fun _ ↦ L.fderiv]
  simp

/-- The Laplacian of a function of class `C²` on an open set is continuous there. -/
theorem _root_.ContDiffOn.continuousOn_laplacian {f : E → F} {s : Set E} (hf : ContDiffOn ℝ 2 f s)
    (hs : IsOpen s) : ContinuousOn (Δ f) s :=
  ((ContinuousLinearMap.continuous _).comp_continuousOn
    ((hf.fderiv_of_isOpen hs (by norm_num)).continuousOn_fderiv_of_isOpen hs le_rfl)).congr
    fun x _ => laplacian_eq_traceL f x

/-- The Laplacian of a function of class `C²` is continuous. -/
theorem _root_.ContDiff.continuous_laplacian {f : E → F} (hf : ContDiff ℝ 2 f) :
    Continuous (Δ f) :=
  continuousOn_univ.1 (hf.contDiffOn.continuousOn_laplacian isOpen_univ)

/-- **The Laplacian in an orthonormal frame**: `Δ f x = ∑ᵢ D²f x (vᵢ, vᵢ)` is the sum of the second
derivative of `f` at `x` on the pairs `(vᵢ, vᵢ)` of an orthonormal basis. -/
theorem laplacian_eq_sum_fderiv_fderiv_orthonormalBasis {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) (f : E → F) (x : E) :
    Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (v i) (v i) := by
  simp [laplacian_eq_iteratedFDeriv_orthonormalBasis f v, iteratedFDeriv_two_apply]

/-- The Laplacian is the sum of the second directional derivatives along an orthonormal basis:
if `fderiv ℝ f` is differentiable at `x`, then `Δ f x = ∑ᵢ ∂ᵥᵢ (∂ᵥᵢ f) x`. -/
theorem laplacian_eq_sum_fderiv_fderiv_apply {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) {f : E → F} {x : E} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    Δ f x = ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hf (differentiableAt_const _)]
  simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] in
/-- Scalar dilation as a continuous linear equivalence. -/
private noncomputable abbrev smulLeftContinuousLinearEquiv (c : ℝ) (hc : c ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)

omit [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] in
/-- **The Laplacian after a linear change of variables.** For a continuous linear equivalence
`e : E ≃L[ℝ] E'` and an orthonormal basis `b` of `E`,
`Δ (f ∘ e) x = ∑ᵢ D²f (e x) (e bᵢ, e bᵢ)`. No differentiability hypothesis is needed. When `e`
is an isometry, `e b` is again an orthonormal basis and this is `(Δ f) (e x)`; in general it is a
second-order operator with constant coefficients applied to `f`. -/
theorem laplacian_comp_continuousLinearEquiv_right_apply [NormedSpace ℝ E'] {ι : Type*}
    [Fintype ι] (e : E ≃L[ℝ] E') (b : OrthonormalBasis ι ℝ E) (f : E' → F) (x : E) :
    Δ (f ∘ e) x = ∑ i, iteratedFDeriv ℝ 2 f (e x) ![e (b i), e (b i)] := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ e) b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (x := x) (Set.mem_univ _) 2
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- **Geometric invariance of the Laplacian under isometries.** For a linear isometry
equivalence `l`, the Laplacian commutes with right composition by `l`:
`Δ (f ∘ l) = (Δ f) ∘ l`. No differentiability hypothesis is needed. -/
theorem laplacian_comp_linearIsometryEquiv_right (l : E ≃ₗᵢ[ℝ] E') (f : E' → F) :
    Δ (f ∘ l) = (Δ f) ∘ l := by
  ext x
  rw [Function.comp_apply, ← LinearIsometryEquiv.coe_toContinuousLinearEquiv l,
    laplacian_comp_continuousLinearEquiv_right_apply _ (stdOrthonormalBasis ℝ E),
    laplacian_eq_iteratedFDeriv_orthonormalBasis f ((stdOrthonormalBasis ℝ E).map l)]
  simp [OrthonormalBasis.map_apply]

/-- **Translation invariance of the Laplacian.** Shifting the argument by a constant `a`
commutes with the Laplacian: `Δ (fun y ↦ f (y + a)) = fun y ↦ (Δ f) (y + a)`. No
differentiability hypothesis is needed. -/
theorem laplacian_comp_add_right (f : E → F) (a : E) :
    Δ (fun y ↦ f (y + a)) = fun y ↦ (Δ f) (y + a) := by
  ext x
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ E)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_comp_add_right']

/-- **Geometric invariance of the Laplacian under affine isometries.** For an affine isometry
equivalence `e`, the Laplacian commutes with right composition by `e`:
`Δ (f ∘ e) = (Δ f) ∘ e`. No differentiability hypothesis is needed. -/
theorem laplacian_comp_affineIsometryEquiv_right (e : E ≃ᵃⁱ[ℝ] E') (f : E' → F) :
    Δ (f ∘ e) = (Δ f) ∘ e := by
  have hcomp : f ∘ e = (fun y ↦ f (y + e 0)) ∘ e.linearIsometryEquiv := by
    funext x
    have hx : e x = e.linearIsometryEquiv x + e 0 := by
      simpa using e.map_vadd (0 : E) x
    simp [Function.comp_apply, hx]
  rw [hcomp, laplacian_comp_linearIsometryEquiv_right e.linearIsometryEquiv
      (fun y ↦ f (y + e 0)),
    laplacian_comp_add_right f (e 0)]
  ext x
  have hx : e x = e.linearIsometryEquiv x + e 0 := by
    simpa using e.map_vadd (0 : E) x
  simp [Function.comp_apply, hx]

/-- **Invariance of the Laplacian under point reflections.** Reflecting the argument through a
point, `y ↦ a - y`, commutes with the Laplacian:
`Δ (fun y ↦ f (a - y)) = fun y ↦ (Δ f) (a - y)`. No differentiability hypothesis is needed. -/
theorem laplacian_comp_sub_left (f : E → F) (a : E) :
    Δ (fun y ↦ f (a - y)) = fun y ↦ (Δ f) (a - y) :=
  laplacian_comp_affineIsometryEquiv_right (AffineIsometryEquiv.constVSub ℝ a) f

/-- **Scaling law for the Laplacian under origin-centered dilation.**

Right-composition by `x ↦ c • x` multiplies the Laplacian by `c ^ 2`. The statement is
unconditional in `f`, matching Mathlib's unconditional definition of `Δ` through iterated
Fréchet derivatives. -/
theorem laplacian_comp_smul_right (c : ℝ) (f : E → F) :
    Δ (fun x ↦ f (c • x)) = fun x ↦ c ^ 2 • (Δ f) (c • x) := by
  by_cases hc : c = 0
  · subst c
    ext x
    simp
  · let l : E ≃L[ℝ] E := smulLeftContinuousLinearEquiv c hc
    have hfun : (fun x : E ↦ f (c • x)) = f ∘ l := by
      funext x
      simp [l, smulLeftContinuousLinearEquiv]
    rw [hfun]
    ext x
    simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ l)
      (stdOrthonormalBasis ℝ E), laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (stdOrthonormalBasis ℝ E), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hder :
        (iteratedFDeriv ℝ 2 (f ∘ l) x)
            ![(stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) i] =
          ((iteratedFDeriv ℝ 2 f (l x)).compContinuousLinearMap fun _ => (l : E →L[ℝ] E))
            ![(stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) i] := by
      have h := l.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (Set.mem_univ (l x)) 2
      simpa [← iteratedFDerivWithin_univ, Set.preimage_univ] using
        congrArg
          (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) F =>
            L ![(stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) i]) h
    rw [hder]
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hx : l x = c • x := by
      simp [l, smulLeftContinuousLinearEquiv]
    rw [hx]
    let M := iteratedFDeriv ℝ 2 f (c • x)
    let v : Fin 2 → E := ![(stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) i]
    -- `compContinuousLinearMap_apply` exposes the two derivative directions as `fun j ↦ c • v j`;
    -- `map_smul_univ` then pulls the two scalar factors out of the bilinear map.
    change M (fun j => c • v j) = c ^ 2 • M v
    simpa [M, v, pow_two] using M.map_smul_univ (fun _ : Fin 2 => c) v

/-- The Laplacian of the squared norm on a finite-dimensional real inner product space is twice
the dimension. -/
@[simp]
theorem laplacian_norm_sq (x : E) :
    Δ (fun y : E => ‖y‖ ^ 2) x = 2 * (Module.finrank ℝ E : ℝ) := by
  rw [laplacian_eq_traceL, fderiv_fderiv_norm_sq, map_nsmul, traceL_innerSL, nsmul_eq_mul,
    Nat.cast_ofNat]

open Gradient in
/-- **The Leibniz rule for the Laplacian.** For scalar functions twice differentiable at `x`,
`Δ (f g) = f Δg + 2 ⟪∇f, ∇g⟫ + g Δf` at `x`. -/
theorem _root_.ContDiffAt.laplacian_fun_mul {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y ↦ f y * g y) x = f x * Δ g x + 2 * ⟪∇ f x, ∇ g x⟫_ℝ + g x * Δ f x := by
  -- Each diagonal Hessian entry of the product, by the second-order product rule.
  have hterm : ∀ v, iteratedFDeriv ℝ 2 (fun y ↦ f y * g y) x ![v, v] =
      f x * iteratedFDeriv ℝ 2 g x ![v, v] + 2 * (fderiv ℝ f x v * fderiv ℝ g x v) +
        g x * iteratedFDeriv ℝ 2 f x ![v, v] := by
    intro v
    simp only [iteratedFDeriv_two_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, fderiv_fderiv_fun_mul_apply hf hg]
    ring
  set b := stdOrthonormalBasis ℝ E
  -- The mixed first-order terms assemble into the inner product of the gradients.
  have hgrad : ⟪∇ f x, ∇ g x⟫_ℝ = ∑ i, fderiv ℝ f x (b i) * fderiv ℝ g x (b i) := by
    rw [← b.sum_inner_mul_inner (∇ f x) (∇ g x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_gradient_left, real_inner_comm, inner_gradient_left]
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) x,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f b) x,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis g b) x, hgrad]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

open Filter Gradient Topology in
/-- **The chain rule for the Laplacian.** For a scalar function `q` twice differentiable at `x`
and a real function `F` twice differentiable at `q x`,
`Δ (F ∘ q) = F'' (q x) ‖∇q‖² + F' (q x) Δq` at `x`. Only the regularity of `F` at `q x` is
used, so `F` may be singular elsewhere, as a negative power is at the origin. -/
theorem _root_.ContDiffAt.laplacian_comp {F : ℝ → ℝ} {q : E → ℝ} {x : E}
    (hF : ContDiffAt ℝ 2 F (q x)) (hq : ContDiffAt ℝ 2 q x) :
    Δ (F ∘ q) x = deriv (deriv F) (q x) * ‖∇ q x‖ ^ 2 + deriv F (q x) * Δ q x := by
  have hqd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ q y :=
    (hq.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hFd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F (q y) :=
    hq.continuousAt.eventually <|
      (hF.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by simp)
  have hfd : fderiv ℝ (F ∘ q) =ᶠ[𝓝 x] fun y ↦ deriv F (q y) • fderiv ℝ q y := by
    filter_upwards [hqd, hFd] with y hqy hFy
    exact (hFy.hasDerivAt.comp_hasFDerivAt y hqy.hasFDerivAt).fderiv
  have hc : HasFDerivAt (fun y ↦ deriv F (q y)) (deriv (deriv F) (q x) • fderiv ℝ q x) x :=
    (((hF.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
      ).comp_hasFDerivAt x hqd.self_of_nhds.hasFDerivAt
  have hq' : DifferentiableAt ℝ (fderiv ℝ q) x :=
    (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- Each diagonal Hessian entry of the composite, by differentiating the chain rule once more.
  have hterm : ∀ v, iteratedFDeriv ℝ 2 (F ∘ q) x ![v, v] =
      deriv (deriv F) (q x) * fderiv ℝ q x v ^ 2 +
        deriv F (q x) * iteratedFDeriv ℝ 2 q x ![v, v] := by
    intro v
    rw [iteratedFDeriv_two_apply, hfd.fderiv_eq, fderiv_fun_smul hc.differentiableAt hq',
      hc.fderiv, iteratedFDeriv_two_apply]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  set b := stdOrthonormalBasis ℝ E
  -- The squared first-order terms assemble into the squared norm of the gradient.
  have hgrad : ‖∇ q x‖ ^ 2 = ∑ i, fderiv ℝ q x (b i) ^ 2 := by
    rw [← b.sum_sq_inner_left (∇ q x)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_gradient_left]
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) x,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis q b) x, hgrad]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

open Gradient in
/-- **The Laplacian of a radial function.** For a function `ρ : ℝ → ℝ` that is `C²` at `‖x‖²`,
the Laplacian of `y ↦ ρ (‖y‖ ^ 2)` at `x` is `4 ‖x‖² ρ'' (‖x‖²) + 2 (dim E) ρ' (‖x‖²)`. Only the
regularity of `ρ` at `‖x‖²` is used, so `ρ` may be singular elsewhere. -/
@[simp]
theorem _root_.ContDiffAt.laplacian_comp_norm_sq {ρ : ℝ → ℝ} {x : E}
    (hρ : ContDiffAt ℝ 2 ρ (‖x‖ ^ 2)) :
    Δ (fun y : E => ρ (‖y‖ ^ 2)) x =
      4 * ‖x‖ ^ 2 * deriv (deriv ρ) (‖x‖ ^ 2) +
        2 * (Module.finrank ℝ E : ℝ) * deriv ρ (‖x‖ ^ 2) := by
  have hgrad : ∇ (fun y : E => ‖y‖ ^ 2) x = (2 : ℝ) • x := by
    simpa only [sub_zero] using gradient_norm_sq_sub (0 : E) x
  have h := hρ.laplacian_comp (x := x) (q := fun y : E => ‖y‖ ^ 2)
    (contDiff_norm_sq ℝ).contDiffAt
  simp only [Function.comp_def] at h
  rw [h, hgrad, laplacian_norm_sq, norm_smul, Real.norm_two]
  ring

open Topology in
/-- The Laplacian vanishes wherever the function vanishes identically: `Δ` is local. -/
theorem tsupport_laplacian_subset (f : E → F) : tsupport (Δ f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport f)
  by_contra hxf
  have h0 : Δ f =ᶠ[𝓝 x] Δ (fun _ : E => (0 : F)) :=
    laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hxf)
  exact hx (by simpa using h0.eq_of_nhds)

/-- The Laplacian of a function with compact support has compact support. -/
theorem _root_.HasCompactSupport.laplacian {f : E → F} (hf : HasCompactSupport f) :
    HasCompactSupport (Δ f) :=
  hf.mono' ((subset_tsupport _).trans (tsupport_laplacian_subset f))

end TauCeti
