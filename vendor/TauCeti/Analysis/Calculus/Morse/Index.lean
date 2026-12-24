/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/Morse/Index.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import TauCeti.Analysis.Calculus.SecondDerivative
public import TauCeti.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.LocallyConvex.Polar
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Matrix.Ideal
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.LinearAlgebra.QuadraticForm.Dual
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# The Morse index

This file defines the Hessian quadratic form of a real-valued function on a real normed space and,
in finite dimensions, its **Morse index**: the negative index of inertia of the Hessian.  Thus the
index is the maximal dimension of a subspace on which the Hessian is negative-definite.

The Hessian quadratic form used here is

`v ↦ fderiv ℝ (fderiv ℝ f) x v v`.

Some statements of the Morse lemma put a factor `2⁻¹` in front of this form.  That positive factor
does not change its negative index, by
`QuadraticForm.sigNeg_smul_of_pos`.  In particular the convention agrees with the normal
form in `TauCeti.Analysis.Calculus.Morse.NormalForm`.

The definition is made at every point, not only at a critical point, since the index of the
Hessian is meaningful there and this keeps regularity and criticality hypotheses on the results
that use them.  It follows Mathlib's total `sigNeg`, whose value is defined to be zero outside
finite dimensions; all results interpreting the value as a Morse-theoretic index assume finite
dimension.  At a nondegenerate critical point the Hessian quadratic form is nondegenerate, so its
positive and negative indices add to the dimension.  Consequently index zero is equivalent to a
positive-definite Hessian.  In finite dimensions, full index is equivalent to a negative-definite
Hessian at every point, with no nondegeneracy hypothesis, and a positive-definite Hessian forces
index zero at every point.

The index depends only on the germ of the function and is invariant under a twice continuously
differentiable change of coordinates with invertible derivative.  Finally, Sylvester's law of
inertia puts the Hessian into a diagonal normal form with weights `±1`; the number of negative
weights is exactly the Morse index.  This is the integer grading of critical points used by the
Morse complex.

## Main declarations

* `TauCeti.hessianQuadraticForm`: the quadratic form defined by the Hessian at a point.
* `TauCeti.morseIndex`: the negative index of inertia of the Hessian quadratic form.
* `TauCeti.morseIndex_comp`, `TauCeti.morseIndex_comp_of_surjective`: invariance under a change of
  coordinates, and more generally under precomposition with a submersion at a critical point.
* `TauCeti.finrank_add_morseIndex_le`: a subspace on which the Hessian is positive semidefinite has
  dimension at most the dimension of the space minus the Morse index.
* `TauCeti.hessianQuadraticForm_eq_prod_slice_right`, `TauCeti.morseIndex_slice_right`: along a
  critical zero section of a function on a product, the Hessian is the vertical Hessian and the
  Morse index is the index of the restriction to the fibre.
* `TauCeti.eventually_morseIndex_le`: the Morse index of a `C²` function is lower
  semicontinuous, also at degenerate and noncritical points.
* `TauCeti.span_range_hessianQuadraticForm_comp_left`, `TauCeti.span_range_hessianQuadraticForm_pi`,
  `TauCeti.span_range_hessianQuadraticForm_prod`, `TauCeti.range_hessianQuadraticForm_comp`: the
  space spanned by the Hessians of the functions `ℓ ∘ φ`, for `ℓ` a continuous linear functional,
  computed from a spanning family of functionals, from the components of `φ`, and after composing
  `φ` at a critical point with a map whose differential is injective.
* `TauCeti.hessianQuadraticForm_quadraticForm`: the Hessian of a quadratic form `Q` is `2 Q` at
  every point.
* `TauCeti.span_range_hessianQuadraticForm_comp_quadraticForm`,
  `TauCeti.span_range_hessianQuadraticForm_prod_quadraticForm`: the Hessians of the functions
  `ℓ ∘ Q` span the line of a quadratic form `Q`, and those of the functions `ℓ ∘ (Q₀, Q₁)` span
  the plane of `Q₀` and `Q₁`.
* `TauCeti.IsNondegenerateCriticalPoint.hessianQuadraticForm_nondegenerate`: the Hessian
  quadratic form at a nondegenerate critical point is nondegenerate.
* `TauCeti.isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate`: in finite
  dimensions, the converse.
* `TauCeti.IsNondegenerateCriticalPoint.hessianQuadraticForm_posDef_iff_morseIndex_eq_zero`:
  index zero characterizes a positive-definite Hessian at a nondegenerate critical point.
* `TauCeti.morseIndex_eq_zero_of_posDef`: a positive-definite Hessian forces index zero.
* `TauCeti.neg_hessianQuadraticForm_posDef_iff_morseIndex_eq_finrank`: in finite dimensions, full
  index characterizes a negative-definite Hessian at every point.
* `TauCeti.isHermitian_toMatrix_toBilinForm_fderiv_fderiv`,
  `TauCeti.IsNondegenerateCriticalPoint.isUnit_det_toMatrix_toBilinForm_fderiv_fderiv` and
  `TauCeti.IsNondegenerateCriticalPoint.signature_toMatrix_toBilinForm_fderiv_fderiv`: in any
  basis, the Hessian matrix is symmetric, and at a nondegenerate critical point it is invertible
  with signature `dim E - 2 ind_x(f)`.
* `TauCeti.IsNondegenerateCriticalPoint.exists_hessianQuadraticForm_equivalent_weightedSumSquares`:
  the Hessian has a diagonal `±1` normal form.
* `TauCeti.exists_continuousLinearEquiv_inv_two_mul_fderiv_fderiv_eq_sum`: an invertible Hessian
  is, in Euclidean coordinates, twice the signed sum of squares of the Morse index, with the
  negative squares first.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 1.
* J. Milnor, *Morse Theory*, Princeton University Press, 1963, §2.
-/

public section

open Filter Function Module Set Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → ℝ} {x : E}

/-- The **Hessian quadratic form** of `f` at `x`, sending `v` to the second derivative of `f` at
`x` evaluated twice on `v`.  The definition uses Mathlib's totalized Fréchet derivative, so no
regularity hypothesis is needed to form it. -/
noncomputable def hessianQuadraticForm (f : E → ℝ) (x : E) : QuadraticForm ℝ E :=
  (fderiv ℝ (fderiv ℝ f) x).toBilinForm.toQuadraticMap

/-- The Hessian quadratic form evaluates the second derivative twice on the same vector. -/
@[simp]
theorem hessianQuadraticForm_apply (f : E → ℝ) (x v : E) :
    hessianQuadraticForm f x v = fderiv ℝ (fderiv ℝ f) x v v := by
  simp only [hessianQuadraticForm, LinearMap.BilinMap.toQuadraticMap_apply,
    ContinuousLinearMap.toBilinForm_apply]

section QuadraticForm

variable [FiniteDimensional ℝ E]

end QuadraticForm

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end Matrix

end TauCeti
