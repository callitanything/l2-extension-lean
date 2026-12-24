/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Operator/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Basic facts about bounded operators

A bounded semilinear map with a value of nonzero seminorm has an isometric scalar homomorphism
(`LinearMap.ringHomIsometric_of_bound`). A semilinear map into a normed space with bounded
values vanishes
(`LinearMap.eq_zero_of_forall_norm_apply_le`). For continuous semilinear maps from a seminormed
space to a normed space, zero operator norm forces the map to vanish. The corresponding normed
group structure is available as an explicit construction, including for strong duals of
seminormed spaces. Every right scalar-multiplication map `toSpanSingleton R e` under a bounded
scalar action of a seminormed ring (`ContinuousLinearMap.exists_norm_toSpanSingleton_apply_le`)
admits a uniform linear norm bound.

The squared norm lost under a continuous semilinear map is bounded below by
`(1 - ‖L‖ ^ 2) * ‖x‖ ^ 2` (`ContinuousLinearMap.one_sub_opNorm_sq_mul_norm_sq_le`).

This file also records a shared uniform-bound lemma for continuous semilinear maps between
seminormed spaces, with respect to an isometric scalar homomorphism. It lets an evaluation
`T i (g i)` pass to the limit when the operators `T i` are eventually uniformly bounded, their
values at the limiting argument converge, and the arguments `g i` converge.
In particular, it supplies the common continuity step for
`StronglyContinuousSemigroup.tendsto_realOperator_apply` and
`StronglyContinuousGroup.tendsto_apply`. It holds more generally for additive maps with a
uniform pointwise bound `‖T i x‖ ≤ C * ‖x‖` (`AddMonoidHomClass.tendsto_apply_of_eventually_bound`).
Consequently a strongly continuous family of such maps `T a` sends a continuous function `f` to
the continuous function `a ↦ T a (f a)` (`AddMonoidHomClass.continuousOn_apply_of_bound`,
`AddMonoidHomClass.continuous_apply_of_bound`). The error of a Newton-type step through an
additive map `D` obeys `‖D (x + s - z)‖ ≤ ‖v + D s‖ + ‖v - D (x - z)‖` for every `v`
(`AddMonoidHomClass.norm_apply_add_sub_le`). Continuous semilinear maps over an isometric scalar
homomorphism whose operator norms tend to zero eventually map any bounded set into any
neighbourhood of `0` (`Filter.Tendsto.eventually_clm_mapsTo_of_opNorm_tendsto_zero`), and they
tend to `T₀` in operator norm when `‖T i - T₀‖` is eventually bounded by a function tending to
zero (`ContinuousLinearMap.tendsto_of_norm_sub_le`).

A left inverse `S` of `T` modulo an error term gives the estimate
`‖x‖ ≤ ‖S‖ ‖T x‖ + ‖(S ∘ T - 1) x‖`
(`ContinuousLinearMap.norm_le_opNorm_mul_norm_add_norm_comp_sub_one`). For a real endomorphism
`T` with `‖T‖ ≤ M`, `‖a v + b T v‖² ≤ (1 + M²) (a² + b²) ‖v‖²`
(`ContinuousLinearMap.norm_smul_add_smul_apply_sq_le`), and over `ℝ` or `ℂ` an endomorphism `B`
with `‖B‖ ≤ 1` satisfies `‖v • B f + conj v • f‖ ≤ 2 ‖v‖ ‖f‖`
(`ContinuousLinearMap.norm_smul_apply_add_conj_smul_le`). A real operator `L` satisfies
`‖L (‖x‖⁻¹ • x)‖ ≤ ‖L‖` (`ContinuousLinearMap.norm_apply_inv_norm_smul_le`). The difference of
two compositions obeys the three-term estimate
`‖A' ∘ B' - A ∘ B‖ ≤ ‖A' - A‖ ‖B' - B‖ + ‖A' - A‖ ‖B‖ + ‖A‖ ‖B' - B‖`
(`ContinuousLinearMap.enorm_comp_sub_comp_le` in extended norms,
`ContinuousLinearMap.norm_comp_sub_comp_le` in operator norms). The conjugates `G ∘ K ∘ M` and
`G' ∘ K' ∘ M'`, with `G` a left inverse of `M` and `G'` a right inverse of `M'`, differ by at most a
combination of `‖K - K'‖` and `‖M - M'‖` (`ContinuousLinearMap.norm_comp_comp_sub_comp_comp_le`),
using the triple-composition bound `ContinuousLinearMap.opNorm_comp_comp_le`, which also bounds
the difference of two inverses through the resolvent identity,
`‖f⁻¹ - g⁻¹‖ ≤ ‖f⁻¹‖ ‖g - f‖ ‖g⁻¹‖`
(`ContinuousLinearMap.IsInvertible.norm_inverse_sub_inverse_le`). Precomposition by an
operator `T`, as a map between spaces of operators, has norm at most `‖T‖`
(`ContinuousLinearMap.norm_precomp_le`). A finite combination `∑ i ∈ s, c i • L i` of operators
with `‖c i‖ ≤ M i` has norm at most `∑ i ∈ s, M i * ‖L i‖`
(`ContinuousLinearMap.norm_sum_smul_le`).

Finally, an operator bounded below is injective
(`ContinuousLinearMap.injective_of_forall_norm_le`), so a lower bound `α ‖x‖ ≤ ‖f x‖` with
`0 < α` gives a trivial kernel (`ContinuousLinearMap.ker_eq_bot_of_forall_mul_norm_le`), its
lower and upper bounds satisfy `1 ≤ ‖f‖ M` on a nontrivial space
(`ContinuousLinearMap.one_le_opNorm_mul_of_forall_norm_le`),
it stays nonzero under a sufficiently small perturbation
(`ContinuousLinearMap.apply_add_ne_zero_of_forall_norm_le`), and it is invertible if it is also
surjective
(`ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le`), with inverse bounded by the
same constant (`ContinuousLinearMap.norm_inverse_apply_le_of_forall_norm_le`). Conversely, an
invertible operator `A : E →L F` satisfies `‖x‖ ≤ ‖A.inverse‖ ‖A x‖`
(`ContinuousLinearMap.IsInvertible.norm_le_norm_inverse_mul_norm`); an invertible
operator `A` on a normed space cancels against its inverse
(`ContinuousLinearMap.ringInverse_apply_apply`, `ContinuousLinearMap.apply_ringInverse_apply`),
and conversely a lower bound `‖x‖ ≤ M ‖A x‖` bounds the norm of the inverse by `M`
(`ContinuousLinearMap.norm_ringInverse_le_of_forall_norm_le`). An operator bounded below
is invertible if a sufficiently nearby operator is invertible
(`ContinuousLinearMap.isUnit_of_forall_mul_norm_le_of_norm_sub_lt`). On a Banach space, an
operator bounded below with dense range is bijective
(`ContinuousLinearMap.bijective_of_denseRange_of_norm_le`), and for
`‖A‖ < 1` the Neumann series solves `v + A x = x` with `‖x‖ ≤ ‖v‖ / (1 - ‖A‖)`
(`ContinuousLinearMap.exists_add_apply_eq_of_norm_lt_one`).
A family of operators continuous at a point and invertible there changes the size of a
function near that point only up to constant factors (`TauCeti.isTheta_clm_apply_of_isUnit`),
and a family continuous and invertible on a compact set does so uniformly there
(`TauCeti.exists_norm_clm_apply_le_and_norm_le_of_isUnit`).

For a sequence `A` of continuous semilinear maps over a common isometric scalar homomorphism and a
sequence `v` of vectors, the weighted norm of the finite Cauchy product
`∑ k ∈ Finset.range (n + 1), A (n - k) (v k)` is bounded termwise by the Cauchy product of the
weighted norms `‖A m‖ * r ^ m` and `‖v k‖ * r ^ k` for `0 ≤ r`
(`TauCeti.norm_sum_range_clm_apply_mul_pow_le`).

The sum `a • L v + b • M w` is bounded using separate bounds on both coefficients,
both operators and both vectors (`ContinuousLinearMap.norm_smul_apply_add_smul_apply_le`).

Over `ℝ` or `ℂ`, two-sided norm bounds `1 - δ < ‖T v‖ < 1 + δ` on a `δ`-net of the unit sphere
extend to bounds `(1 - 3 δ) ‖v‖ ≤ ‖T v‖ ≤ (1 + 3 δ) ‖v‖` on the whole space
(`ContinuousLinearMap.norm_apply_bounds_of_net`). Over a normed `ℝ`-algebra the operator norm is
homogeneous for integer multiples (`ContinuousLinearMap.normSMulClass_int`), and an operator sending
the ball `ball 0 r`, `r > 0`, into `ball 0 s` has operator norm at most `s / r`
(`ContinuousLinearMap.opNorm_le_of_mapsTo_ball`), so at most one when it maps `ball 0 r` into
itself (`ContinuousLinearMap.opNorm_le_one_of_mapsTo_ball`). Conversely, a continuous semilinear
map of operator norm at most `κ` maps `ball y (r / κ)` into `ball (L y) r`
(`ContinuousLinearMap.mapsTo_ball_div_of_opNorm_le`).

If `J * J = -1` for a continuous linear operator `J` on a normed space over any nontrivially
normed field, then the block-diagonal operator `diag(J, J)` on `V × V` also squares to `-1`
(`TauCeti.prodMap_mul_self_eq_neg_one`), and `a + J b = y` holds exactly when `b - J a = -J y`
(`ContinuousLinearMap.add_apply_eq_iff_sub_apply_eq_neg_apply`).

A first-order estimate for continuous semilinear maps `B B' : F →SL[σ] E` over the same isometric
scalar homomorphism `σ`: if `B` sends `y` to `v`, with `‖B‖ ≤ K`, and `u` is within `ε' ‖v‖` of
`y`, where `0 ≤ ε'` and `K ε' ≤ 1 / 2`, then any `B'` close to `B` sends `u` close to `v`
(`ContinuousLinearMap.norm_sub_apply_le_of_apply_eq`). If a perturbation `(ΔA, Δb)` makes `y`
an exact solution, `(A + ΔA) y = b + Δb`, then the residual satisfies
`‖b - A y‖ ≤ ‖ΔA‖ ‖y‖ + ‖Δb‖` (`ContinuousLinearMap.norm_sub_apply_le_of_add_apply_eq`).

If `a₀ ‖w‖² ≤ g w` and `‖S‖ ≤ m`, then `‖p‖² + ‖q‖² + ‖v‖²` is bounded by
`(2 + 2 m²) / a₀ (g p + g (q - S v) + g v)`, comparing an energy density with a perturbed middle
term to the squared norms (`TauCeti.norm_sq_add_norm_sq_add_norm_sq_le`).

For a continuous linear map `c` valued in a normed algebra `𝕜'` over the scalars and a vector `f`
of a normed `𝕜'`-space, the rank-one map `c.smulRight f : x ↦ c x • f` has norm at most `‖c‖ ‖f‖`
(`ContinuousLinearMap.norm_smulRight_le`). Mathlib's `ContinuousLinearMap.norm_smulRight_apply`
is the equality for scalar-valued `c`; the inequality applies for instance to the real-linear maps
`(ContinuousLinearMap.id ℝ ℂ).smulRight f` into a complex normed space, which have norm at most
`‖f‖` (`ContinuousLinearMap.norm_id_smulRight_le`).

A **metric quotient map**, an operator `q` with `‖q‖ ≤ 1` lifting every vector of norm less than
`r` to a vector of norm less than `r`, maps each open ball about `0` onto the open ball of the same
radius (`ContinuousLinearMap.image_ball_eq_ball`). On a function supported in `closedBall 0 t`,
scalar multiplication by the values of a continuous semilinear map `L` costs at most `t * ‖L‖`
(`ContinuousLinearMap.norm_apply_smul_le_of_support_subset_closedBall`).

The identity operator `1` has operator norm at most one on every seminormed space
(`ContinuousLinearMap.norm_one_le`), and the affine map `z ↦ A z + v` given by a continuous
semilinear map `A` is `‖A‖₊`-Lipschitz (`ContinuousLinearMap.lipschitzWith_add_const`).
Bounded linear endomorphisms of a seminormed space act continuously on it
(`ContinuousLinearMap.instContinuousSMul`).
-/

public section

open scoped Topology
open Filter

namespace LinearMap

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NormedField 𝕜₂] [AddCommGroup E]
  [Module 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜₂ F] {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]

end LinearMap

namespace AddMonoidHomClass

variable {G X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] [FunLike G X Y]
  [AddMonoidHomClass G X Y]

end AddMonoidHomClass

namespace ContinuousLinearMap

/-- The extended operator norm is continuous for the operator topology. This instance also
fixes the standard extended norm when forming integrability statements for iterated operators. -/
noncomputable instance instContinuousENorm {𝕜 𝕜₂ E F : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
    {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ] : ContinuousENorm (E →SL[σ] F) :=
  (@SeminormedAddGroup.toESeminormedAddMonoid (E →SL[σ] F) inferInstance).toContinuousENorm

section Semilinear

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜₂ F]
  {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]

end Semilinear

section SemilinearFamily

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
  {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ] {ι : Type*} {l : Filter ι} {T : ι → E →SL[σ] F}

end SemilinearFamily

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
variable [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

section Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

end Inverse

section SmulRight

variable {𝕜 𝕜' E F : Type*} [NontriviallyNormedField 𝕜] [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]

end SmulRight

section Net

variable {𝕜 V F : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

end Net

section IntSMul

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

end IntSMul

section MapsToBall

section

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]

end

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

end MapsToBall

section MetricQuotient

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]

end MetricQuotient

section Support

variable {𝕜 𝕜₂ E F G : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F] [SeminormedAddGroup G] [SMulZeroClass F G]
  [IsBoundedSMul F G]

end Support

end ContinuousLinearMap

namespace TauCeti

section

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

end

section

open Filter Topology

variable {𝕜 α E : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace α] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [CompleteSpace E] {Φ : α → E →L[𝕜] E} {σ : α → E} {a : α}

end

section

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

end

end TauCeti

namespace ContinuousLinearMap

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

section FirstOrder

variable {𝕜₁ 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜₁ E] [NormedSpace 𝕜₂ F]
  {σ : 𝕜₂ →+* 𝕜₁} [RingHomIsometric σ]

end FirstOrder

end ContinuousLinearMap

end
