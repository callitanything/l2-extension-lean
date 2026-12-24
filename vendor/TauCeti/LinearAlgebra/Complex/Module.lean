/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/Complex/Module.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.Tactic.FastInstance
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Real-linear evaluation and scalar multiplication on the complex plane

A real-linear map out of the complex plane is determined by its values at `1` and `I`.
It lifts to a complex-linear map exactly when it sends `I` to `I • L 1`
(`LinearMap.exists_restrictScalars_eq_iff_apply_I_eq`).
In particular, a complex scalar action decomposes into its real and imaginary parts.
This decomposition applies to any real module structure compatible with the complex action.

For a real-linear map `L` into a complex module, its defect from complex linearity
`e ↦ L e + I • L (I * e)` is conjugate-linear and is therefore determined by its value at `1`.
A real-linear map is unchanged by conjugating its argument exactly when it vanishes at `I`
(`LinearMap.forall_apply_conj_eq_iff`). A real-linear map with `L I = A (L 1)`, for `A`
squaring to `-1`, satisfies `L (b * I) = A (L b)` for every `b`
(`LinearMap.apply_mul_I_eq_of_apply_I_eq`), so it vanishes once it vanishes at one nonzero point
(`LinearMap.eq_zero_of_apply_I_eq_of_apply_eq_zero`), and a real-linear map intertwines
multiplication by `I` with such an `A` exactly when `L I = A (L 1)`
(`LinearMap.forall_apply_I_mul_eq_iff_apply_I_eq`), or equivalently when
`L 1 + A (L I) = 0` (`LinearMap.forall_apply_I_mul_eq_iff`). Two real-linear maps that
anticommute with such structures agree once they agree at one frame vector
(`LinearMap.eq_of_apply_eq_of_anticommute`), so a two-sided Cauchy–Riemann identity is tested at
that vector (`LinearMap.add_comp_comp_eq_smul_iff_apply_one`).
A real linear functional on `ℂ` killing a unit vector `τ` is a multiple of the cross product
`w ↦ (conj τ * w).im` with `τ` (`LinearMap.apply_eq_mul_im_conj_mul`), and this cross product,
measured from a base point, commutes with affine combinations
(`Complex.im_conj_mul_smul_add_smul_sub`).
A real-bilinear map is unchanged by conjugating both arguments exactly when it vanishes at
`(1, I)` and `(I, 1)` (`LinearMap.forall_apply_conj_apply_conj_eq_iff`).
Multiplication by `I` and by `-I` are mutually inverse on any complex multiplication action,
and multiplying twice by `I` is negation in a complex module (`Complex.I_smul_I_smul`).
Multiplication by `I` squares to `-1` as a real-linear endomorphism of a complex module
(`Complex.toLinearMap_I_comp_toLinearMap_I`), so it negates a real scalar multiple it surrounds
(`Complex.I_smul_smul_I_smul`).

A real-linear map between complex modules that commutes with multiplication by `I` is complex
linear (`LinearMap.map_smul_of_map_I_smul`, `LinearMap.complexOfMapISmul`), and one that
anticommutes with it is conjugate-linear (`LinearMap.map_smul_eq_conj_smul_of_map_I_smul`). An
additive map which at each vector either commutes or anticommutes with `I` does one of the two
everywhere (`AddMonoidHom.forall_map_I_smul_eq_or_forall_map_I_smul_eq_neg`), so a real-linear
such map is semilinear for the identity or for complex conjugation
(`LinearMap.exists_algHom_map_smul_of_map_I_smul`). The non-instance `RestrictScalars.realModule`
normalizes the restricted real module at the additive-group parent for use in constructions on real
modules.

Likewise an `ℝ`-algebra map out of the complex plane is determined by its value at `I`, so a
conjugacy `g z = w * f z * w⁻¹` by a unit `w` between two such maps holds everywhere once it holds
at `I` (`Units.conj_complexAlgHom_apply`).

The real part `ℜ a = (a + a*) / 2` of an element of a complex star module is `a` corrected by
half its skew difference `a* - a` (`TauCeti.realPart_eq_add_half_star_sub`). Every element `a` of
a complex star module is a complex combination of skew-adjoint ones, its skew-adjoint part plus `I`
times the skew-adjoint part of `-I • a` (`TauCeti.skewAdjointPart_add_I_smul_skewAdjointPart`).
Hence, in a complex star algebra, an element commuting with every skew-adjoint element commutes
with everything
(`TauCeti.commute_of_forall_mem_skewAdjoint_commute`). For a real-linear `J`
with `J ∘ J = -1`, the map `a + b i ↦ a - b J` from `ℂ` is multiplicative
(`TauCeti.re_smul_sub_im_smul_apply_mul`). Multiplication by `-I` is a real linear equivalence
from the skew-adjoint onto the self-adjoint elements, with inverse multiplication by `I`
(`skewAdjoint.negISMulEquiv`), extending Mathlib's `skewAdjoint.negISMul`. The self-adjoint
complex numbers are the real ones (`Complex.mem_range_algebraMap_of_isSelfAdjoint`), and `I`, as a
unit, is skew-adjoint (`Complex.val_mk0_I_mem_skewAdjoint`).

A vector lies in the real span of a complex basis exactly when its coordinates are real
(`Module.Basis.mem_span_real_range_iff`). In particular, the real span of the standard basis of
`ι → ℂ` is `ℝ^ι`, the vectors with real entries (`TauCeti.mem_span_real_range_basisFun_iff`).
-/

public section

namespace LinearMap

/-- A real-linear map out of the complex plane is evaluated in the real basis `(1,I)`. -/
theorem apply_eq_re_smul_one_add_im_smul_I {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (L : ℂ →ₗ[ℝ] F) (z : ℂ) : L z = z.re • L 1 + z.im • L Complex.I := by
  -- Fold the right side into `L` of the real-basis expansion `z.re • 1 + z.im • I = z`.
  rw [← map_smul, ← map_smul, ← map_add]
  simp

end LinearMap

namespace Complex

/-- Decompose a complex scalar action into its real and imaginary parts. -/
@[simp]
lemma re_smul_add_im_smul {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V]
    [IsScalarTower ℝ ℂ V] (z : ℂ) (v : V) :
    z.re • v + z.im • (I • v) = z • v := by
  simpa only [LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply, one_smul]
    using (LinearMap.apply_eq_re_smul_one_add_im_smul_I
      ((LinearMap.toSpanSingleton ℂ V v).restrictScalars ℝ) z).symm

end Complex

namespace Submodule

end Submodule

namespace Module.Basis

end Module.Basis

namespace LinearMap

open Complex ComplexConjugate

/-- Rotating `L 1 + I • L I` by the conjugate of `e` gives the derivative of `L` along `e` plus
`I` times its derivative along `I * e`: the map `e ↦ L e + I • L (I * e)` is conjugate-linear. For
`L` the derivative of a map `u` at `w + r e^{iθ}` and `e = e^{iθ}`, these are the radial derivative
and `r⁻¹` times the angular derivative of `(r, θ) ↦ u (w + r e^{iθ})`. -/
theorem conj_smul_apply_one_add_I_smul_apply_I {F : Type*} [AddCommGroup F] [Module ℝ F]
    [Module ℂ F] [IsScalarTower ℝ ℂ F] (L : ℂ →ₗ[ℝ] F) (e : ℂ) :
    conj e • (L 1 + I • L I) = L e + I • L (I * e) := by
  rw [L.apply_eq_re_smul_one_add_im_smul_I e, L.apply_eq_re_smul_one_add_im_smul_I (I * e),
    ← re_smul_add_im_smul (conj e)]
  simp only [mul_re, I_re, I_im, mul_im, conj_re, conj_im, smul_add, smul_smul, I_mul_I]
  module

end LinearMap

namespace Complex

open ComplexConjugate

end Complex

namespace TauCeti

end TauCeti

namespace skewAdjoint

open Complex

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]

end skewAdjoint

section ComplexOfMapISmul

namespace AddMonoidHom

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

end AddMonoidHom

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℝ W] [Module ℂ W] [IsScalarTower ℝ ℂ W]

namespace LinearMap

/-- A real-linear map between complex modules that commutes with multiplication by `I` is
complex linear: `u (z • v) = z • u v`. -/
theorem map_smul_of_map_I_smul (u : V →ₗ[ℝ] W) (h : ∀ v, u (Complex.I • v) = Complex.I • u v)
    (z : ℂ) (v : V) : u (z • v) = z • u v := by
  -- Split `z • v` into real multiples of `v` and `I • v`.
  rw [← Complex.re_smul_add_im_smul z v, map_add, map_smul, map_smul, h,
    Complex.re_smul_add_im_smul]

/-- A real-linear map between complex modules that commutes with multiplication by `I`, as a
complex-linear map. -/
def complexOfMapISmul (u : V →ₗ[ℝ] W) (h : ∀ v, u (Complex.I • v) = Complex.I • u v) :
    V →ₗ[ℂ] W where
  toFun := u
  map_add' := u.map_add
  map_smul' := u.map_smul_of_map_I_smul h

@[simp]
theorem coe_complexOfMapISmul (u : V →ₗ[ℝ] W) (h : ∀ v, u (Complex.I • v) = Complex.I • u v) :
    ⇑(u.complexOfMapISmul h) = u :=
  funext fun _ ↦ rfl

end LinearMap

end ComplexOfMapISmul

namespace Units

end Units
