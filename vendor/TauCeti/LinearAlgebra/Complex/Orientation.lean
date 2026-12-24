/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/Complex/Orientation.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.Complex.Orientation
public import Mathlib.RingTheory.AlgebraTower
public import TauCeti.LinearAlgebra.Complex.Module
public import Mathlib.Algebra.Star.Center
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity

/-!
# The canonical real orientation of a complex vector space

A complex basis `b` of a complex vector space `E` determines the real basis
`(b₀, I • b₀, b₁, I • b₁, …)` of `E` (`Module.Basis.complexToReal`). The real change-of-basis
determinant between two such real bases is the squared modulus of the complex one
(`Module.Basis.det_complexToReal`), so it is positive and all complex bases induce the same real
orientation. A finite-dimensional complex vector space therefore carries a canonical real
orientation `TauCeti.complexOrientation E`, which involves no choice of basis. Complex-linear
equivalences transport it, so complex-linear automorphisms preserve it. On `ℂ` itself it is
Mathlib's standard orientation `Complex.orientation`.

The canonical orientation of a product `E × F` is the ordered product `Orientation.prod` of the
canonical orientations of the factors, the first factor's directions before the second's: the
real basis underlying the complex product basis `(b, c)` is the real basis of `b` followed by that
of `c`. Exchanging two factors of real dimensions `m` and `n` multiplies a product orientation by
`(-1) ^ (m * n)`; for complex factors both real dimensions are even, so the exchange carries the
product of the canonical orientations of `E` and `F` to that of `F` and `E`. More generally, a
complex-linear equivalence `E × F ≃ G × H` carries the product of the canonical orientations of `E`
and `F` to that of `G` and `H`.

This is the linear model for the canonical orientation of a complex manifold, whose chart
transitions have complex-linear derivatives.

A conjugate-linear equivalence `f : E → F`, such as the quaternionic structure `j` of a
two-dimensional complex space or charge conjugation on the kernel and cokernel of a complex-linear
Dirac operator, is real-linear (`LinearEquiv.restrictScalarsₛₗ`). It does not preserve canonical
orientations: in the real basis `(b₀, I • b₀, …)` it sends `I • bᵢ` to `-(I • f bᵢ)`, so it
multiplies the canonical orientation by `(-1) ^ n`, where `n` is the complex dimension. In
particular the real determinant of a conjugate-linear automorphism has the sign of `(-1) ^ n`.
Applied separately to the kernel and to the cokernel of a complex-linear map, the two signs
multiply to `(-1) ^ ind`, where `ind` is its complex index. This is the contribution of the
complex Dirac factor to the sign of charge conjugation on Seiberg–Witten determinant lines, as in
[Taubes, *SW ⇒ Gr*] and [Morgan, *The Seiberg–Witten equations*]; the linear algebra itself is
standard.

The real module structure of `E` is an ambient one compatible with the complex structure
(`IsScalarTower ℝ ℂ E`), as for a complex normed space or a real space with a complex structure.

## Main definitions

* `Module.Basis.complexToReal`: the real basis `(b i, I • b i)` underlying a complex basis `b`.
* `TauCeti.complexOrientation`: the canonical real orientation of a complex vector space, indexed
  by `Fin (2 * finrank ℂ E)`.

## Main results

* `Module.Basis.det_complexToReal`: the real determinant between the real bases underlying two
  complex bases is the squared modulus of their complex determinant.
* `Module.Basis.orientation_complexToReal_eq`: all complex bases give the same real orientation.
* `Module.Basis.complexOrientation_eq`: every complex basis computes the canonical orientation.
* `LinearEquiv.map_complexOrientation`: complex-linear equivalences transport canonical
  orientations.
* `LinearEquiv.map_restrictScalarsₛₗ_complexOrientation`: conjugate-linear equivalences multiply
  canonical orientations by `(-1) ^ n`, `n` the complex dimension.
* `LinearEquiv.neg_one_pow_mul_det_restrictScalarsₛₗ_pos`: the real determinant of a
  conjugate-linear automorphism has the sign of `(-1) ^ n`.
* `TauCeti.reindex_complexOrientation_complex`: on `ℂ`, the canonical orientation is
  `Complex.orientation`.
* `Complex.map_equivRealProdLm_orientation`: the real coordinates `z ↦ (Re z, Im z)` carry
  `Complex.orientation` to the standard orientation of `ℝ × ℝ`.
* `TauCeti.prod_complexOrientation`: the product of the canonical orientations of `E` and `F` is
  the canonical orientation of `E × F`.
* `TauCeti.map_prodComm_prod_complexOrientation`: exchanging the factors carries the product of
  canonical orientations of `E` and `F` to that of `F` and `E`, with sign `1`.
* `LinearEquiv.map_prod_complexOrientation`, `LinearEquiv.map_prod_prod_complexOrientation`:
  complex-linear equivalences of products carry products of canonical orientations to products of
  canonical orientations.
* `LinearEquiv.map_complexOrientation_eq_prod_prod`: a complex-linear equivalence onto a triple
  product carries the canonical orientation to the product of the canonical orientations.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, §1.
* D. Huybrechts, *Complex Geometry: An Introduction*, §1.2.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996) (charge conjugation).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996 (charge conjugation).
-/

public section

open Module

namespace Module.Basis

variable {ι ι' E F : Type*}
  [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]

/-- The real basis underlying a complex basis `b`: its vectors are `b i` at index `(i, 0)` and
`I • b i` at index `(i, 1)`. -/
noncomputable def complexToReal (b : Basis ι ℂ E) : Basis (ι × Fin 2) ℝ E :=
  Complex.basisOneI.smulTower' b

/-- The vectors of the real basis `b.complexToReal` are `Complex.basisOneI k • b i`, that is,
`b i` and `I • b i`. -/
@[simp]
theorem complexToReal_apply (b : Basis ι ℂ E) (i : ι) (k : Fin 2) :
    b.complexToReal (i, k) = Complex.basisOneI k • b i :=
  smulTower'_apply _ _ _

variable [Fintype ι] [DecidableEq ι]

end Module.Basis

namespace TauCeti

variable (E : Type*) [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E]

end TauCeti

namespace Module.Basis

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E]

end Module.Basis

namespace LinearEquiv

open TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]

end LinearEquiv

/-! ### Conjugate-linear equivalences -/

namespace LinearEquiv

open TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

end LinearEquiv

namespace TauCeti

end TauCeti

namespace Complex

end Complex

namespace TauCeti

/-! ### Products -/

section Prod

-- `Module.Finite ℝ E` follows from the scalar tower, but `Orientation.prod` takes it as an
-- instance argument.
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] [Module.Finite ℝ E] [AddCommGroup F] [Module ℂ F] [Module ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F] [Module.Finite ℝ F]

variable {G H K : Type*} [AddCommGroup G] [Module ℂ G] [Module ℝ G] [IsScalarTower ℝ ℂ G]
  [FiniteDimensional ℂ G] [Module.Finite ℝ G] [AddCommGroup H] [Module ℂ H] [Module ℝ H]
  [IsScalarTower ℝ ℂ H] [FiniteDimensional ℂ H] [Module.Finite ℝ H] [AddCommGroup K] [Module ℂ K]
  [Module ℝ K] [IsScalarTower ℝ ℂ K] [FiniteDimensional ℂ K] [Module.Finite ℝ K]

end Prod

end TauCeti
