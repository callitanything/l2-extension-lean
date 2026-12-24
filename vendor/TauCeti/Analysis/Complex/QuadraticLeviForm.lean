/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/QuadraticLeviForm.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.InnerProductSpace.SquaredDistance

/-!
# Levi forms and inertia of the quadratic models

This file computes the Levi form, the Hessian and the Morse index of the model quadratic functions
of complex Morse theory on a complex normed space `V`. The Levi-form and Hessian formulas hold in
any dimension; the Morse indices are computed for finite-dimensional `V`, of complex dimension `n`.

* The Levi form of a real quadratic function `z ↦ B z z` is the Levi form of its polarization
  `B.flip + B`.
* For a continuous complex bilinear form `q`, the real part `z ↦ Re (q z z)` of the holomorphic
  quadratic form has vanishing Levi form. Multiplication by `I` negates its Hessian, so its
  positive and negative indices of inertia agree, and its radical is the kernel of the
  polarization `q.flip + q`. Hence its Morse index is the complex rank of `q.flip + q`; it is `n`
  when `q.flip + q` is nondegenerate.
* The squared norm `z ↦ ‖z‖ ^ 2` of a complex inner product space is the positive Hermitian
  quadratic function: its Levi form is the inner product `⟪v, w⟫_ℂ`, so it is strictly
  plurisubharmonic, and its Morse index is zero.
  Every positive definite Hermitian form on a finite-dimensional complex space is the inner
  product of some inner product space structure, so this is the general positive Hermitian
  quadratic function.
* For real `t`, the sum `z ↦ t ‖z‖ ^ 2 + Re (q z z)` has Levi form `t ⟪·, ·⟫`; in particular
  `z ↦ ‖z‖ ^ 2 + Re (q z z)` still has the inner product as Levi form. On `ℂⁿ` with the diagonal
  form `q(z, z) = ∑ j, a j * z j ^ 2` (`a j` real), the Morse index of `‖z‖ ^ 2 + Re (q z z)` is
  the number of `j` with `1 < |a j|`. Choosing `a`, every index between `0` and `n` occurs for a
  strictly plurisubharmonic quadratic function, so the index bound `λ ≤ n` for strictly
  plurisubharmonic functions cannot be improved.
* On a complex inner product space of any dimension, for a finite family `ℓ` of continuous
  complex linear functionals, the function `a ‖z‖² + Re (∑ⱼ c j (ℓ j z)²)` has Hessian
  quadratic form `v ↦ 2 (a ‖v‖² + Re (∑ⱼ c j (ℓ j v)²))` and Levi form `a ⟪·, ·⟫`; only the
  indexing family is required to be finite. For `ℓ j = ⟪b j, ·⟫` with `b` an
  orthonormal basis of a finite-dimensional complex inner product space, its Morse index is
  `∑ⱼ ([a < ‖c j‖] + [a < -‖c j‖])`. In coordinates it is `∑ⱼ (a |zⱼ|² + Re (c j zⱼ²))`, and each
  coordinate contributes the inertia of `a |w|² + Re (c j w²)` on `ℂ`, whose real eigenvalues are
  `a ± ‖c j‖`. With one coefficient `c` for all `j`, the index is `n [a < ‖c‖] + n [a < -‖c‖]`:
  for `a > 0` the function is strictly plurisubharmonic, and its Morse index jumps from `0` to
  the complex dimension when `‖c‖` crosses `a`. The diagonal example on `ℂⁿ` above is the case
  of the standard basis, `a = 1` and real `c j`.

## Main results

* `ContinuousLinearMap.leviForm_apply_self`: the Levi form of `z ↦ B z z`.
* `ContinuousLinearMap.hessianQuadraticForm_re_apply_self`,
  `ContinuousLinearMap.leviForm_re_apply_self`: the Hessian and the Levi form of `Re (q z z)`.
* `ContinuousLinearMap.morseIndex_re_apply_self_add_finrank_ker`: the Morse index of `Re (q z z)`
  plus the complex dimension of the kernel of `q.flip + q` is `n`.
* `TauCeti.leviForm_norm_sq`, `TauCeti.morseIndex_norm_sq_complex`: the Levi form of `‖z‖ ^ 2`
  is the inner product, and its Morse index is zero.
* `TauCeti.extendRCLike_fderiv_norm_sq`: the complex-linear extension of the real differential
  of `‖z‖ ^ 2` at `x` is `2 ⟪x, ·⟫_ℂ`.
* `TauCeti.leviForm_norm_sq_comp_apply`, `TauCeti.leviForm_re_sq_comp_apply`: for a continuous
  complex linear `ℓ`, the Levi forms of `‖ℓ z‖ ^ 2` and of `(Re (ℓ z)) ^ 2` are `⟪ℓ v, ℓ w⟫_ℂ`
  and `⟪ℓ v, ℓ w⟫_ℂ / 2`.
* `TauCeti.leviForm_norm_sq_proj_apply`, `TauCeti.leviForm_re_sq_proj_apply`: on `ℂ^ι`, the Levi
  forms of `‖z i‖ ^ 2` and of `(Re (z i)) ^ 2` are `conj (v i) * w i` and `conj (v i) * w i / 2`.
* `ContinuousLinearMap.hessianQuadraticForm_mul_norm_sq_add_re_apply_self`,
  `ContinuousLinearMap.leviForm_mul_norm_sq_add_re_apply_self`: the Hessian and the Levi form of
  `a ‖z‖ ^ 2 + Re (q z z)`; the Levi form is `a ⟪·, ·⟫`.
* `TauCeti.hessianQuadraticForm_mul_norm_sq_add_re_sum_mul_sq`,
  `TauCeti.leviForm_mul_norm_sq_add_re_sum_mul_sq`: the same for `q z z = ∑ⱼ c j (ℓ j z)²`, a
  weighted sum of squares of finitely many continuous linear functionals `ℓ j`, on a complex
  inner product space of any dimension.
* `TauCeti.leviForm_euclidean_norm_sq_add_sum_re_sq`,
  `TauCeti.morseIndex_euclidean_norm_sq_add_sum_re_sq`: on `ℂⁿ`, the Levi form of
  `‖z‖ ^ 2 + ∑ j, a j * Re (z j ^ 2)` is the standard inner product and its Morse index is the
  number of `j` with `1 < |a j|`.
* `OrthonormalBasis.morseIndex_mul_norm_sq_add_re_sum_mul_inner_sq`: the Morse index of
  `a ‖z‖² + Re (∑ⱼ c j ⟪b j, z⟫²)` for an orthonormal basis `b`.
* `OrthonormalBasis.morseIndex_mul_norm_sq_add_re_mul_sum_inner_sq`: the Morse index of
  `a ‖z‖² + Re (c ∑ⱼ ⟪b j, z⟫²)`.

## References

* J. Milnor, *Morse Theory*, Princeton University Press, 1963, §7.
* R. Hain, *Notes on the Morse theory of complex manifolds*.
-/

public section

open Complex ComplexConjugate Module
open scoped InnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-! ### Real quadratic functions -/

/-! ### The real part of a holomorphic quadratic form -/

section HolomorphicQuadratic

variable (q : V →L[ℂ] V →L[ℂ] ℂ)

end HolomorphicQuadratic

/-! ### The squared norm and its holomorphic perturbations -/

section NormSq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **The Levi form of the squared norm** of a complex inner product space is the inner product.
In particular the squared norm is strictly plurisubharmonic. -/
@[simp]
theorem leviForm_norm_sq (x : E) : leviForm (fun z ↦ ‖z‖ ^ 2) x = innerₛₗ ℂ := by
  ext v w
  apply Complex.ext <;>
  simp [fderiv_fderiv_norm_sq_apply_complex, inner_smul_left, inner_smul_right] <;> ring

variable (q : E →L[ℂ] E →L[ℂ] ℂ)

end NormSq

/-! ### Hermitian plus holomorphic quadratic functions in an orthonormal basis -/

section OrthonormalBasis

open scoped InnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]

end OrthonormalBasis

/-! ### A diagonal example on `ℂⁿ` -/

section Diagonal

open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι]

end Diagonal

end TauCeti
