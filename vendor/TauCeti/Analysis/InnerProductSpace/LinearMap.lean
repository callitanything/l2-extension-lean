/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/LinearMap.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# The inner product as a continuous sesquilinear map

Forgetting the continuity of the inner product `innerSL 𝕜 : E →L⋆[𝕜] E →L[𝕜] 𝕜` gives the
sesquilinear map `innerₛₗ 𝕜` (`ContinuousLinearMap.toLinearMap₁₂_innerSL`); over `ℝ` this is the
bilinear form `innerₗ E`, which is defined as `innerₛₗ ℝ`. Together with the conversion rules
of `TauCeti/Topology/Algebra/Module/Spaces/ContinuousLinearMap.lean`, this turns metric lowerings
`innerSL ℝ ∘L T` into the bilinear forms `innerₗ E ∘ₗ T`, to which the algebraic API of bilinear
forms applies.

An operator `T` whose matrix coefficients satisfy `‖⟪η, T ξ⟫‖ ≤ C ‖ξ‖ ‖η‖` has norm at most `C`
(`ContinuousLinearMap.opNorm_le_of_norm_inner_le`), and the coefficients of a bilinear map `T`
into a real inner product space satisfy `|⟪T a b, c⟫| ≤ ‖T‖ ‖a‖ ‖b‖ ‖c‖`
(`ContinuousLinearMap.abs_inner_apply₂_le`). An operator `D` with
`⟪D f, g⟫ = ⟪H (T f), T g⟫ + ⟪w, S f g⟫` has norm at most `‖T‖² ‖H‖ + ‖S‖ ‖w‖`
(`ContinuousLinearMap.opNorm_le_of_forall_inner_eq`); this is the pointwise bound for the Hessian
of a composition `u ∘ Φ`, with `T = DΦ` and `S = D²Φ`.

A linear map multiplying all norms by `c` multiplies inner products by `c²`
(`LinearMap.inner_map_map_of_norm_map_eq_mul`); this generalises the case `c = 1` of
`LinearIsometry.inner_map_map`.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

/-- Forgetting continuity of the inner product gives the sesquilinear map `innerₛₗ 𝕜`. -/
@[simp]
theorem toLinearMap₁₂_innerSL {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] :
    toLinearMap₁₂ (innerSL 𝕜 : E →L⋆[𝕜] E →L[𝕜] 𝕜) = innerₛₗ 𝕜 :=
  LinearMap.ext₂ fun _ _ ↦ by
    rw [toLinearMap₁₂_apply_apply_apply, innerSL_apply_apply, innerₛₗ_apply_apply]

end ContinuousLinearMap

namespace LinearMap

end LinearMap
