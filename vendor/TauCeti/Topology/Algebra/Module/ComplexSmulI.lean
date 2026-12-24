/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Module/ComplexSmulI.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
public import TauCeti.LinearAlgebra.Complex.Module

/-!
# Multiplication by `i` on complex modules

Multiplication by `i` is a real continuous linear automorphism of any complex module with a
compatible real scalar action (`IsScalarTower ℝ ℂ X`) and continuous multiplication by constant
scalars, with inverse multiplication by `-i`. It is the conjugating operator by which complex
linearity of a real-linear map is tested: a continuous real-linear map between complex modules that
commutes with it is continuous complex-linear, and post-composing any continuous real-linear map
with multiplication by `i` preserves invertibility.

## Main definitions and results

* `Complex.smulIEquiv`: multiplication by `i` as a real continuous linear equivalence, with
  `smulIEquiv_apply`, `smulIEquiv_symm_apply`, and `smulIEquiv_comp`.
* `ContinuousLinearMap.isInvertible_I_smul_iff`: `(Complex.I • L).IsInvertible ↔ L.IsInvertible`
  for a continuous real-linear map `L : Y →L[ℝ] X`.
* `ContinuousLinearMap.ker_I_smul`: `(Complex.I • L).ker = L.ker`.
* `ContinuousLinearMap.complexOfMapISmul`: a continuous real-linear map between complex modules
  that commutes with multiplication by `i`, as a continuous complex-linear map.
* `ContinuousLinearMap.exists_restrictScalars_eq_iff_apply_I_eq`: a continuous real-linear map
  out of `ℂ` has a continuous complex-linear lift exactly when it sends `I` to `I • ℓ 1`.
  The reverse implication parallels Mathlib’s `LinearMap.complexOfReal` and
  `ContinuousLinearMap.complexOfReal` (`Mathlib.Analysis.Complex.Conformal`), without requiring
  a norm on the codomain.
* `ContinuousLinearMap.commute_I_smul_one_iff`: a continuous real-linear endomorphism commutes
  with the operator `I • 1` exactly when it commutes with multiplication by `i` on vectors.
* `ContinuousLinearEquiv.complexOfMapISmul`: the corresponding conversion of continuous
  real-linear equivalences, preserving their forward and inverse maps.
-/

public section

namespace Complex

variable (X : Type*) [AddCommGroup X] [TopologicalSpace X] [Module ℝ X] [Module ℂ X]
  [IsScalarTower ℝ ℂ X] [ContinuousConstSMul ℂ X]

/-- Multiplication by `i` as a real continuous linear equivalence of a complex module with a
compatible real scalar action and continuous multiplication by constant scalars. -/
noncomputable def smulIEquiv : X ≃L[ℝ] X :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 I I_ne_zero)

variable {X}

@[simp]
theorem smulIEquiv_apply (x : X) : smulIEquiv X x = I • x := by
  simp [smulIEquiv, Units.smul_def]

/-- Post-composing a continuous real-linear map with `Complex.smulIEquiv` multiplies it by `I`. -/
@[simp]
theorem smulIEquiv_comp {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    (L : Y →L[ℝ] X) :
    (smulIEquiv X : X →L[ℝ] X).comp L = I • L := by
  ext y
  simp

end Complex

namespace ContinuousLinearMap

end ContinuousLinearMap

section ComplexOfMapISmul

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℝ W] [Module ℂ W] [IsScalarTower ℝ ℂ W]

namespace ContinuousLinearMap

variable [TopologicalSpace V] [TopologicalSpace W]

/-- A continuous real-linear map between complex modules that commutes with multiplication by
`I`, as a continuous complex-linear map. -/
def complexOfMapISmul (u : V →L[ℝ] W) (h : ∀ v, u (Complex.I • v) = Complex.I • u v) :
    V →L[ℂ] W :=
  ⟨u.toLinearMap.complexOfMapISmul h, by
    simpa only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.coe_complexOfMapISmul]
      using u.cont⟩

@[simp]
theorem coe_complexOfMapISmul (u : V →L[ℝ] W) (h : ∀ v, u (Complex.I • v) = Complex.I • u v) :
    ⇑(u.complexOfMapISmul h) = u :=
  u.toLinearMap.coe_complexOfMapISmul h

end ContinuousLinearMap

namespace ContinuousLinearEquiv

variable [TopologicalSpace V] [TopologicalSpace W]

end ContinuousLinearEquiv

end ComplexOfMapISmul

end
