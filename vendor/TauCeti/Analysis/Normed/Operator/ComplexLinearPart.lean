/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Operator/ComplexLinearPart.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.LinearAlgebra.Complex.Module
public import TauCeti.Topology.Algebra.Module.ComplexSmulI
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.Analysis.Normed.Module.RCLike.Basic

/-!
# The complex-linear part of a real-linear operator

A continuous real-linear operator `Ψ : E →L[ℝ] F` between complex topological modules has a
**complex-linear part**

`Ψ.complexLinearPart z = ½ (Ψ z - i Ψ (i z))`,

which is a continuous complex-linear operator (`ContinuousLinearMap.complexLinearPart`). Its
underlying real-linear map is the algebraic complex-linear part `TauCeti.complexLinearPart` for the
complex structures given by multiplication by `i`
(`ContinuousLinearMap.coe_complexLinearPart`). Likewise the **complex-antilinear part**
`Ψ.complexAntilinearPart z = ½ (Ψ z + i Ψ (i z))` is a continuous complex-antilinear operator
(`ContinuousLinearMap.complexAntilinearPart`), and `Ψ` is the sum of its two parts. A
complex-linear operator is its own complex-linear part and has zero complex-antilinear part, and
taking either part commutes with composition by complex-linear operators on either side. Between
complex normed spaces both parts depend continuously on `Ψ`
(`ContinuousLinearMap.continuous_complexLinearPart`,
`ContinuousLinearMap.continuous_complexAntilinearPart`), so a continuous family of real-linear
operators has continuous families of complex-linear and complex-antilinear parts. The
complex-linear part of a continuous real-linear projection onto a complex submodule is a
continuous complex-linear projection onto it, so a complex submodule complemented over the reals
is complemented over the complex numbers (`Submodule.ClosedComplemented.of_restrictScalars`).
For real structures on `E` and `F` given separately and compatible with the complex ones, the
complex-antilinear part is a continuous real-linear operator on `E →L[ℝ] F`
(`ContinuousLinearMap.complexAntilinearPartL`), an idempotent operator whose fixed points are the
complex-antilinear maps (`ContinuousLinearMap.complexAntilinearPartL_eq_self_iff`) and whose kernel
consists of the complex-linear maps (`ContinuousLinearMap.complexAntilinearPartL_eq_zero_iff`).

For a real-linear map `Ψ` between complex inner product spaces preserving the standard
symplectic form `Im ⟪·, ·⟫`, the complex-linear part `P` and the complex-antilinear part `A`
satisfy `‖P z‖² = ‖z‖² + ‖A z‖²` (`ContinuousLinearMap.norm_sq_complexLinearPart_apply`).
So the complex-linear part of a linear symplectic map is injective, and for an endomorphism of a
finite-dimensional space it is a complex-linear automorphism
(`ContinuousLinearMap.complexLinearPartEquiv`), in particular of nonzero determinant
(`ContinuousLinearMap.det_complexLinearPart_ne_zero`). This is how the graph of a linear
symplectic map is moved into place by complex-linear automorphisms in
`TauCeti.LinearAlgebra.TotallyReal.Maslov.Symplectic`.

## Main declarations

* `ContinuousLinearMap.complexLinearPart`: the complex-linear part of a real-linear operator.
* `ContinuousLinearMap.complexAntilinearPart`: the complex-antilinear part of a real-linear
  operator, with `ContinuousLinearMap.complexLinearPart_add_complexAntilinearPart_apply`.
* `ContinuousLinearMap.complexLinearPart_add`, `ContinuousLinearMap.complexLinearPart_smul`, …:
  real-linearity in the operator.
* `ContinuousLinearMap.complexLinearPart_restrictScalars`: a complex-linear operator is its own
  complex-linear part.
* `ContinuousLinearMap.complexLinearPart_restrictScalars_comp`,
  `ContinuousLinearMap.complexLinearPart_comp_restrictScalars`: compatibility with composition by
  complex-linear operators.
* `ContinuousLinearMap.restrictScalars_complexLinearPart`: the underlying real-linear operator
  `½ (Ψ - i ∘ Ψ ∘ i)`.
* `ContinuousLinearMap.continuous_complexLinearPart`: continuity in the operator.
* `ContinuousLinearMap.complexLinearPartL`: the complex-linear part as a continuous real-linear
  retraction of scalar restriction.
* `Submodule.ClosedComplemented.of_restrictScalars`: a complex submodule with a continuous
  real-linear projection onto it has a continuous complex-linear one.
* `ContinuousLinearMap.complexAntilinearPart_add`, `ContinuousLinearMap.complexAntilinearPart_smul`,
  `ContinuousLinearMap.complexAntilinearPart_restrictScalars`,
  `ContinuousLinearMap.complexAntilinearPart_restrictScalars_comp`,
  `ContinuousLinearMap.complexAntilinearPart_comp_restrictScalars`,
  `ContinuousLinearMap.continuous_complexAntilinearPart`: the same API for the complex-antilinear
  part.
* `ContinuousLinearMap.complexAntilinearPartL`: the complex-antilinear part as a continuous
  real-linear operator on real-linear maps, for arbitrary compatible real structures, with
  `ContinuousLinearMap.complexAntilinearPartL_eq_self_iff`,
  `ContinuousLinearMap.complexAntilinearPartL_eq_zero_iff` and the postcomposition and
  precomposition rules `ContinuousLinearMap.complexAntilinearPartL_restrictScalars_comp` and
  `ContinuousLinearMap.complexAntilinearPartL_comp_restrictScalars`.
* `ContinuousLinearMap.norm_sq_complexLinearPart_apply`: the norm identity for a linear map
  preserving `Im ⟪·, ·⟫`.
* `ContinuousLinearMap.complexLinearPartEquiv`: the complex-linear part of such a map, as a
  complex-linear automorphism in finite dimension.
* `ContinuousLinearMap.det_complexLinearPart_ne_zero`: its determinant is nonzero.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 2.2 (the complex-linear part of a real-linear map).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, Section 2.2 (linear symplectic maps of `ℂⁿ` and their complex-linear parts).
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace ContinuousLinearMap

section Module

variable {E F G : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E] [Module ℂ E]
  [IsScalarTower ℝ ℂ E] [ContinuousConstSMul ℂ E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module ℝ F] [Module ℂ F]
  [IsScalarTower ℝ ℂ F] [ContinuousConstSMul ℝ F] [ContinuousConstSMul ℂ F]
  [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [Module ℝ G] [Module ℂ G]
  [IsScalarTower ℝ ℂ G] [ContinuousConstSMul ℝ G] [ContinuousConstSMul ℂ G]

/-- The **complex-linear part** `z ↦ ½ (Ψ z - i Ψ (i z))` of a continuous real-linear operator
between complex modules, as a continuous complex-linear operator. -/
def complexLinearPart (Ψ : E →L[ℝ] F) : E →L[ℂ] F :=
  complexOfMapISmul
    ((2⁻¹ : ℝ) • (Ψ - (Complex.smulIEquiv F : F →L[ℝ] F).comp
      (Ψ.comp (Complex.smulIEquiv E : E →L[ℝ] E))))
    fun v => by
      have hI : Complex.I • Complex.I • Ψ (Complex.I • v) = -Ψ (Complex.I • v) := by
        rw [smul_smul, Complex.I_mul_I, neg_one_smul]
      simp only [smul_apply, sub_apply, comp_apply, ContinuousLinearEquiv.coe_coe,
        Complex.smulIEquiv_apply, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
      linear_combination (norm := module) (2⁻¹ : ℝ) • hI

/-- The defining formula of the complex-linear part. -/
@[simp]
theorem complexLinearPart_apply (Ψ : E →L[ℝ] F) (v : E) :
    Ψ.complexLinearPart v = (2⁻¹ : ℝ) • (Ψ v - Complex.I • Ψ (Complex.I • v)) := by
  simp [complexLinearPart]

/-- The **complex-antilinear part** `z ↦ ½ (Ψ z + i Ψ (i z))` of a continuous real-linear
operator between complex modules, as a continuous complex-antilinear operator. -/
def complexAntilinearPart (Ψ : E →L[ℝ] F) : E →L⋆[ℂ] F where
  toFun v := (2⁻¹ : ℝ) • (Ψ v + Complex.I • Ψ (Complex.I • v))
  map_add' v w := by simp only [map_add, smul_add]; module
  map_smul' c v := by
    -- Split `c • v` into real multiples of `v` and `I • v`.
    rw [← Complex.re_smul_add_im_smul c v, ← Complex.re_smul_add_im_smul (starRingEnd ℂ c)]
    simp only [smul_add, smul_comm Complex.I, smul_smul, Complex.I_mul_I, neg_smul, one_smul,
      map_add, map_smul, map_neg, Complex.conj_re, Complex.conj_im]
    module
  cont := by fun_prop

/-- The defining formula of the complex-antilinear part. -/
@[simp]
theorem complexAntilinearPart_apply (Ψ : E →L[ℝ] F) (v : E) :
    Ψ.complexAntilinearPart v = (2⁻¹ : ℝ) • (Ψ v + Complex.I • Ψ (Complex.I • v)) :=
  (rfl)

end Module

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

section CompatibleRealStructure

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

variable (E F)

end CompatibleRealStructure

end Normed

/-! ### The complex-linear part of a linear symplectic map -/

section Symplectic

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

variable [FiniteDimensional ℂ V]

end Symplectic

end ContinuousLinearMap

/-! ### Complex complements from real ones -/

section ClosedComplemented

open Complex

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module ℝ V]
  [Module ℂ V] [IsScalarTower ℝ ℂ V] [ContinuousConstSMul ℂ V]

end ClosedComplemented

/-! ### The complex-antilinear part as an operator on real-linear maps -/

namespace ContinuousLinearMap

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  [IsScalarTower ℝ ℂ G]

end ContinuousLinearMap
