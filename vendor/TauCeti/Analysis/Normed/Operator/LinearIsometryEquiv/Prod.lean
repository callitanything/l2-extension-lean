/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Operator/LinearIsometryEquiv/Prod.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.LinearAlgebra.Prod

/-!
# Linear isometric equivalences on product spaces

This file provides linear isometric equivalences on product spaces `E × F`:

* `LinearIsometryEquiv.prodCongr`: componentwise products of linear isometric equivalences, with
  pointwise evaluation (`LinearIsometryEquiv.prodCongr_apply`) and inverse
  (`LinearIsometryEquiv.prodCongr_symm`).
* `LinearIsometryEquiv.negFst`: the reflection `(x, y) ↦ (-x, y)` negating the first coordinate,
  which on `ℝ × ℝ` exchanges the two ends of a strip or cylinder. Precomposition with it
  preserves operator norms by Mathlib's `ContinuousLinearMap.opNorm_comp_linearIsometryEquiv`.
-/

public section

namespace LinearIsometryEquiv

section ProdCongr

variable {𝕜 E F E' F' : Type*} [Semiring 𝕜]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F']
  [Module 𝕜 E] [Module 𝕜 F] [Module 𝕜 E'] [Module 𝕜 F']

end ProdCongr

section NegFst

variable (R E F : Type*) [Semiring R] [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [Module R E] [Module R F]

/-- The reflection `(x, y) ↦ (-x, y)` of `E × F`, negating the first coordinate, as a linear
isometry equivalence. -/
def negFst : E × F ≃ₗᵢ[R] E × F where
  toLinearEquiv := (LinearEquiv.neg R).prodCongr (LinearEquiv.refl R F)
  norm_map' z := by simp [Prod.norm_def]

end NegFst

end LinearIsometryEquiv
