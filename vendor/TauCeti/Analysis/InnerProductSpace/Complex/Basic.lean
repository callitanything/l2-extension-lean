/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/Complex/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Extend

/-!
# Real and complex inner product compatibility and real-span isotropy

Let `E` be a seminormed group carrying both an `RCLike` inner product over `𝕜` (in particular `ℂ`)
and a real inner product for the same norm. Because both inner products satisfy the norm-square
identity on `(E, +, ‖·‖)`, polarization forces `⟪x, y⟫_ℝ = RCLike.re ⟪x, y⟫_𝕜`
(`TauCeti.inner_real_eq_re_inner`) without any separate compatibility hypothesis. This applies
simultaneously to `InnerProductSpace.rclikeToReal` (and `InnerProductSpace.complexToReal`) and to
spaces such as `EuclideanSpace ℂ ι` whose coordinatewise real inner product is only propositionally
equal to `Re ⟪·, ·⟫_ℂ`. For `𝕜 = ℂ` the imaginary part is then `Im ⟪x, y⟫_ℂ = ⟪i x, y⟫_ℝ`
(`TauCeti.im_inner_eq_real_inner_I_smul`). Multiplying both vectors by `ζ : 𝕜` scales their
`𝕜`-inner product by `‖ζ‖ ^ 2` (`TauCeti.inner_smul_smul`), so it preserves it when `‖ζ‖ = 1`
(`TauCeti.inner_smul_smul_of_norm_eq_one`), and on a space with a compatible real inner product it
scales the real inner product by `‖ζ‖ ^ 2` too (`TauCeti.real_inner_smul_smul`), preserving it
when `‖ζ‖ = 1` (`TauCeti.real_inner_smul_smul_of_norm_eq_one`).

On any complex inner product space, Hermitian symmetry gives `Im ⟪x, x⟫_ℂ = 0`, so pairwise
vanishing of `Im ⟪·, ·⟫_ℂ` on a generating set `s` extends by `ℝ`-bilinearity to all pairs in
`Submodule.span ℝ s` (`Set.Pairwise.im_inner_eq_zero_of_mem_span`). Geometrically, this expresses
isotropy of the real span for the alternating form `Im ⟪·, ·⟫_ℂ` (the standard Kähler/symplectic
form when `E` is normed), which becomes the Lagrangian condition when the real span has half the
ambient real dimension.

Conversely, let `E` be a real inner product space with a compatible complex structure. The
complex-linear extension `⟪v, w⟫_ℂ = ⟪v, w⟫ - i ⟪v, i w⟫` of `⟪v, ·⟫`
(`Module.Dual.extendRCLike`) is complex-linear in `w` and real-linear in `v`, and its real part is
`⟪v, w⟫` (`TauCeti.re_extendRCLike_innerₗ`). If multiplication by `i` preserves the real inner
product, as it does for the real part of a Hermitian metric, then it is conjugate-linear in `v`
(`TauCeti.extendRCLike_innerₗ_smul_left`) and Hermitian (`TauCeti.conj_extendRCLike_innerₗ`): it
is the Hermitian form whose real part is the given inner product. A complex-linear map symmetric for
the real inner product is also symmetric for this form
(`TauCeti.extendRCLike_innerₗ_apply_eq_of_isSymmetric`). Whether or not `i` preserves it,
a finite Parseval frame `(vᵢ)` for the real inner product, such as a real orthonormal basis, gives
`∑ᵢ ⟪vᵢ, y⟫_ℂ vᵢ = 2 y` (`TauCeti.sum_extendRCLike_innerₗ_smul_eq`).

## Main results

* `TauCeti.inner_real_eq_re_inner`: `⟪x, y⟫_ℝ = RCLike.re ⟪x, y⟫_𝕜` whenever a `𝕜`-inner product
  (for `[RCLike 𝕜]`) and a real inner product share the same seminormed group structure.
* `TauCeti.im_inner_eq_real_inner_I_smul`: `Im ⟪x, y⟫_ℂ = ⟪i x, y⟫_ℝ` on such a space for `𝕜 = ℂ`.
* `TauCeti.inner_smul_smul`: `⟪ζ • x, ζ • y⟫_𝕜 = ‖ζ‖ ^ 2 * ⟪x, y⟫_𝕜` for `ζ : 𝕜`.
* `TauCeti.inner_smul_smul_of_norm_eq_one`: `⟪ζ • x, ζ • y⟫_𝕜 = ⟪x, y⟫_𝕜` when `‖ζ‖ = 1`.
* `LinearMap.inner_inv_sqrt_smul_apply_eq_div`: scaling a linear map by `(√c)⁻¹` divides the
  pairings of its images by `c` when `0 ≤ c`.
* `TauCeti.real_inner_smul_smul`: `⟪ζ • x, ζ • y⟫_ℝ = ‖ζ‖ ^ 2 * ⟪x, y⟫_ℝ` for `ζ : 𝕜` on such a
  space.
* `TauCeti.real_inner_smul_smul_of_norm_eq_one`: `⟪ζ • x, ζ • y⟫_ℝ = ⟪x, y⟫_ℝ` when `‖ζ‖ = 1`.
* `Set.Pairwise.im_inner_eq_zero_of_mem_span`: if `Im ⟪x, y⟫_ℂ` vanishes for distinct elements of
  `s`, then `Im ⟪x, y⟫_ℂ = 0` for all `x, y ∈ Submodule.span ℝ s`.
* `TauCeti.real_inner_smul_left_eq_real_inner_smul_right`: multiplication by a real complex number
  is symmetric for a real inner product.
* `TauCeti.extendRCLike_innerₗ_smul_left`, `TauCeti.conj_extendRCLike_innerₗ`: for an `i`-invariant
  real inner product, `⟪v, w⟫ - i ⟪v, i w⟫` is a Hermitian form.
* `TauCeti.extendRCLike_innerₗ_apply_eq_of_isSymmetric`: a complex-linear map symmetric for the
  real inner product is symmetric for `⟪v, w⟫ - i ⟪v, i w⟫`.
* `TauCeti.extendRCLike_innerₗ_eq_inner`: when the real inner product is the real part of a complex
  one, `⟪v, w⟫ - i ⟪v, i w⟫` is that complex inner product.
* `TauCeti.inner_apply_eq_neg_inner_apply_of_isometry`: an endomorphism that a real isometry onto
  a complex inner product space carries to multiplication by `i` is skew-adjoint.
* `TauCeti.inner_map_map_eq_zero_of_isometry`: for such an isometry `κ`, a vector real-orthogonal
  to `p` and to `J p` is carried to a vector Hermitian orthogonal to `κ p`.
* `TauCeti.apply_apply_eq_neg_of_isometry`: such an endomorphism squares to `-1`.
* `TauCeti.sum_extendRCLike_innerₗ_smul_eq`: a Parseval frame `y = ∑ᵢ ⟪vᵢ, y⟫ vᵢ` for the real
  inner product gives `∑ᵢ ⟪vᵢ, y⟫_ℂ vᵢ = 2 y` for the complex pairings.
* `TauCeti.abs_im_inner_le_norm` and `TauCeti.abs_im_inner_eq_norm_iff`: imaginary-part
  Cauchy–Schwarz inequality `|Im ⟪u, v⟫_ℂ| ≤ ‖u‖ * ‖v‖` and its imaginary-proportionality equality
  criterion.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

/-- On any seminormed space carrying both a `𝕜`-inner product (for an `RCLike` field `𝕜`) and a
real inner product for the same norm, the real inner product equals the real part of the
`𝕜`-inner product. -/
theorem inner_real_eq_re_inner (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [InnerProductSpace ℝ E] (x y : E) :
    ⟪x, y⟫_ℝ = RCLike.re ⟪x, y⟫_𝕜 := by
  linarith [norm_add_sq (𝕜 := 𝕜) x y, norm_add_sq_real x y]

end TauCeti

namespace LinearMap

end LinearMap

namespace Set.Pairwise

end Set.Pairwise

/-! ### The Hermitian form of an `i`-invariant real inner product -/

section ExtendRCLike

open ComplexConjugate

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℂ E]
  [IsScalarTower ℝ ℂ E]

end TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℂ E]
  [IsScalarTower ℝ ℂ E]

end ExtendRCLike

namespace TauCeti

section ImInner

open Complex InnerProductSpace

end ImInner

end TauCeti
