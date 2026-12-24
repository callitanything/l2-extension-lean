/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/Euclidean/Space.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Real coordinates of complex vectors

`complexToRealEuclidean` identifies a finite complex vector with its real and imaginary
coordinate blocks as a real continuous linear equivalence. It uses the product topology
on complex vectors and the Euclidean topology on the real coordinates, so both directions
are measurable for the Borel structures. `complexToRealPi` is the same splitting with plain
functions `ι ⊕ ι → ℝ` as target, the coordinate spaces in which semialgebraic subsets of
complex coordinate spaces are formed.
-/

public section

namespace TauCeti

variable (ι : Type*) [Fintype ι]

/-- Split a complex vector into its real and imaginary coordinate blocks, as a real
continuous linear equivalence. -/
noncomputable def complexToRealEuclidean : (ι → ℂ) ≃L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ WithLp.toLp 2 (Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im))
      invFun := fun x i ↦ (x (Sum.inl i) : ℂ) + (x (Sum.inr i) : ℂ) * Complex.I
      left_inv := by intro z; ext i; simp
      right_inv := by intro x; ext j; cases j <;> simp
      map_add' := by intro z w; ext j; cases j <;> simp
      map_smul' := by intro r z; ext j; cases j <;> simp }

@[simp]
theorem complexToRealEuclidean_apply (z : ι → ℂ) (k : ι ⊕ ι) :
    complexToRealEuclidean ι z k =
      Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im) k := (rfl)

end TauCeti
