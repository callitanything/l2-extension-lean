/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/Trace/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Trace

/-!
# Metric trace of a bilinear map

This file defines the metric trace of a bilinear map `W × W → N`, with values in any real vector
space `N`, on a finite-dimensional real inner product space `W`. For `N = ℝ` this is the metric
trace of a bilinear form; for a vector-valued form, such as the second covariant derivative of a
section, it is again vector-valued. The definition contracts the form against Mathlib's canonical
covariant tensor, making it independent of any choice of basis.

## Main definitions

* `LinearMap.BilinMap.metricTrace`: the metric trace of a real bilinear map.
* `LinearMap.metricTraceCompl₂`: for a bilinear map `C : W → P → N`, the contraction
  `L ↦ tr ((u, w) ↦ C u (L w))` of `C` against a linear map `L : W → P` in its second slot, as a
  linear map in `L`.

## Main statements

* `InnerProductSpace.canonicalCovariantTensor_eq_sum_dualBasis`: in an arbitrary basis `b`, the
  canonical covariant tensor is `∑ᵢ bᵢ ⊗ b'ᵢ`, where `b'` is the dual basis of `b` for the inner
  product.
* `LinearMap.BilinMap.metricTrace_eq_sum`: in an orthonormal basis, the metric trace is the sum of
  the diagonal values, so it is at most the dimension times a bound on these
  (`LinearMap.BilinMap.norm_metricTrace_le`).
* `LinearMap.BilinMap.metricTrace_eq_sum_dualBasis`: in an arbitrary basis, the metric trace pairs
  the basis with its metric dual basis.
* `LinearMap.BilinMap.metricTrace_eq_sum_inv_gram`: in an arbitrary basis, the metric trace
  contracts the form against the inverse Gram matrix of the basis.
* `LinearMap.BilinMap.metricTrace_eq_trace_inv_gram_mul_toMatrix`: in an arbitrary basis, the
  metric trace of a bilinear form is the matrix trace of the inverse Gram matrix times the matrix
  of the form.
* `LinearMap.BilinMap.metricTrace_flip`: the metric trace is invariant under transposing the
  arguments.
* `LinearMap.BilinMap.metricTrace_compr₂`: the metric trace commutes with a linear map applied to
  the values.
* `LinearMap.BilinMap.metricTrace_compl₁₂_linearIsometryEquiv`: the metric trace is invariant
  under pulling the form back along a linear isometric equivalence.
* `LinearMap.BilinMap.metricTrace_innerₗ_smulRight`: the metric trace of the rank-one map
  `(v, w) ↦ ⟪u, v⟫ • A w` is `A u`, and `LinearMap.BilinMap.metricTrace_compl₂_innerₗ_smulRight`
  that of `(v, w) ↦ C v (⟪u, w⟫ • p)` is `C u p`.
* `LinearMap.BilinMap.metricTrace_inner`: the metric trace of the inner product is the real
  dimension.
* `LinearMap.metricTraceCompl₂_comp`: if `L` and `K` intertwine `C` and `C'`,
  `C' u (L p) = K (C u p)`, then contracting `C'` against `L ∘ A` is `K` applied to the
  contraction of `C` against `A`.
-/

public section

open LinearMap (BilinMap)
open scoped InnerProductSpace TensorProduct

namespace LinearMap.BilinMap

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {N : Type*} [AddCommMonoid N] [Module ℝ N]

/-- The metric trace of an `N`-valued bilinear map on `W`, obtained by contracting it against the
canonical covariant tensor of the inner product. -/
noncomputable def metricTrace : BilinMap ℝ W N →ₗ[ℝ] N :=
  (LinearMap.applyₗ (InnerProductSpace.canonicalCovariantTensor W)).comp
    (TensorProduct.uncurry (.id ℝ) W W N)

/-- The metric trace is evaluation on the canonical covariant tensor. -/
theorem metricTrace_apply (B : BilinMap ℝ W N) :
    metricTrace B = TensorProduct.lift B (InnerProductSpace.canonicalCovariantTensor W) := by
  rw [metricTrace, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, TensorProduct.uncurry]
  simp only [LinearMap.coe_mk, AddHom.coe_mk]

/-- In an orthonormal basis, the metric trace is the sum of the diagonal values. -/
theorem metricTrace_eq_sum {ι : Type*} [Fintype ι] (B : BilinMap ℝ W N)
    (b : OrthonormalBasis ι ℝ W) : metricTrace B = ∑ i, B (b i) (b i) := by
  rw [metricTrace_apply, InnerProductSpace.canonicalCovariantTensor_eq_sum W b, map_sum]
  simp only [TensorProduct.lift.tmul]

/-- The metric trace of the inner product is the real dimension. -/
@[simp]
theorem metricTrace_inner : metricTrace (innerₗ W) = Module.finrank ℝ W := by
  rw [metricTrace_eq_sum (innerₗ W) (stdOrthonormalBasis ℝ W)]
  simp

end LinearMap.BilinMap

namespace LinearMap

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {P N : Type*} [AddCommMonoid P] [Module ℝ P] [AddCommMonoid N] [Module ℝ N]

end LinearMap
