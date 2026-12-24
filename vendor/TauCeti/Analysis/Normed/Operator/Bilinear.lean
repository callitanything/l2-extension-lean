/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Operator/Bilinear.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# Continuous bilinear maps

A family of continuous bilinear maps gives a continuous bilinear map into the product
(`ContinuousLinearMap.piBilin`), with coordinatewise evaluation.

Evaluating continuous linear maps at a fixed vector `v` (`ContinuousLinearMap.apply 𝕜 G v`) has
operator norm at most `‖v‖` (`ContinuousLinearMap.opNorm_apply_apply_le`). Every continuous
`R`-linear endomorphism of a commutative semiring `R` is its value at `1` times the identity
(`ContinuousLinearMap.eq_apply_one_smul_id`), and every continuous `𝕜`-bilinear map
`𝕜 →L[𝕜] 𝕜 →L[𝕜] 𝕜` on a nontrivially normed field `𝕜` is its value at `(1, 1)` times
`ContinuousLinearMap.mul 𝕜 𝕜` (`ContinuousLinearMap.eq_apply_one_one_smul_mul`).

A continuous linear map `u : W →L[𝕜] V` pulls a continuous bilinear map `B` on `V` back to the
bilinear map `B (u ·) (u ·)` on `W`. This operation is itself continuous and linear in `B`
(`ContinuousLinearMap.pullbackBilinL`), so that it commutes with derivatives of families of
bilinear maps, such as the coordinate expressions of metrics. In particular, pulling back each
value of a continuous family of multilinear maps valued in bilinear maps, along `u` in every
argument, gives a continuous family
(`Continuous.pullbackBilinL_compContinuousMultilinearMap`). Pulling back along a bijection preserves
nondegeneracy (`ContinuousLinearMap.injective_bilinearComp`). Pulling back a continuous family
of bilinear maps along two fixed maps is also a continuous linear operation
(`ContinuousLinearMap.bilinearCompL`), giving `ContinuousOn.bilinearComp` and
`Continuous.bilinearComp` even when all spaces are only seminormed.

The quadratic map `x ↦ B x x` of a continuous bilinear map is Lipschitz on every ball, with a
constant proportional to the radius: `‖B x x - B y y‖ ≤ ‖B‖ (‖x‖ + ‖y‖) ‖x - y‖`
(`ContinuousLinearMap.norm_apply_apply_sub_apply_apply_le`). This is the quadratic estimate on the
nonlinear terms of an equation that is quadratic in its unknown.

For a continuous map of two variables, semilinear in each argument with respect to isometric
scalar homomorphisms (for instance sesquilinear), the sum `∑ i ∈ s, A (u i) (v i)` is bounded by
`‖A‖ * ∑ i ∈ s, ‖u i‖ * ‖v i‖` (`ContinuousLinearMap.norm_sum_apply_apply_le`); along a finite
orthonormal basis taken twice, this is the dimension times `‖A‖`. Every value satisfies the
Young-type bound `‖B u v‖ ≤ ‖B‖ * ((c⁻¹ * ‖u‖ ^ 2 + c * ‖v‖ ^ 2) / 2)` for `c > 0`
(`ContinuousLinearMap.norm_apply_apply_le_mul_add_sq`), and an `RCLike`-valued sesquilinear (or
bilinear) form `a` satisfies `|RCLike.re (a u u)| ≤ ‖a‖ * ‖u‖ ^ 2`
(`ContinuousLinearMap.abs_re_apply_self_le`).

For a continuous bilinear map `B : G × V → H`, the expression `B(A ∘ D, v)` is linear in each of
`A`, `D` and `v`; `ContinuousLinearMap.compPrecompL E F B` is the continuous bilinear map
`(D, v) ↦ (A ↦ B(A ∘ D, v))` that treats `A` as a separate factor
(`ContinuousLinearMap.compPrecompL_apply`). The derivative of a convolution with a scalar kernel is
computed along `precompR` of the scalar multiplication, which is the scalar multiplication of the
space of continuous linear maps (`ContinuousLinearMap.precompR_lsmul`).

Postcomposition with a continuous linear map `a` has norm at most `‖a‖`
(`ContinuousLinearMap.norm_compL_apply_le`). Composing a bilinear map `f` with linear maps `g` and
`h` gives a bilinear map of norm at most `‖f‖ ‖g‖ ‖h‖` (`ContinuousLinearMap.norm_bilinearComp_le`),
and the bilinear map
`(h, k) ↦ B h k • c` has norm at most `‖c‖ ‖B‖`
(`ContinuousLinearMap.norm_smulRightL_flip_comp_le`).

Pulling back along continuous linear equivalences keeps a bilinear map `B₀ : V →L V' →L G`
invertible as a map to the dual (`ContinuousLinearMap.IsInvertible.bilinearComp`), and
conversely (`ContinuousLinearMap.isInvertible_bilinearComp_iff`). It conjugates the comparison
operator `B₀⁻¹ ∘ B` of two such maps by the equivalence in the first slot
(`ContinuousLinearMap.inverse_bilinearComp_comp_bilinearComp`). This is how operators built from a
pair of bilinear forms, such as the Morse congruence of a form with a reference form, transform
under a linear change of coordinates.

An invertible bilinear map `B₀ : V →L V →L G` determines adjoints of operators on `V`: the
adjoint `ContinuousLinearMap.pairingAdjoint B₀ X` is characterized by
`B₀ (adj X w) w' = B₀ w (X w')` (`ContinuousLinearMap.IsInvertible.pairingAdjoint_apply`). It
reverses products, fixes the identity, and tends to the identity as `B₀` stays near an
invertible map and `X` tends to the identity. On Banach spaces the comparison operator
`B₀⁻¹ ∘ B` also tends to the identity as both maps tend to the same invertible map
(`ContinuousLinearMap.IsInvertible.tendsto_inverse_comp`).

On normable spaces over nontrivially normed fields, with isometric scalar homomorphisms `σ₁₃`,
`σ₂₃` and `σ₂₃` surjective, the flip of a continuous pairing `μ : E →SL[σ₁₃] F →SL[σ₂₃] H` is
Mathlib's flip: `μ.toLinearMap.pairingFlip hμ = μ.flip`, where `hμ` is a proof of joint continuity
of `μ`, that is, continuity of `Function.uncurry fun x y ↦ μ x y`, which callers supply
explicitly (`ContinuousLinearMap.pairingFlip_eq_flip`). Forgetting continuity via
`ContinuousLinearMap.toLinearMap₁₂` commutes with `flip` and `bilinearComp`
(`ContinuousLinearMap.toLinearMap₁₂_flip`, `ContinuousLinearMap.toLinearMap₁₂_bilinearComp`).
For a form `B : V →L[𝕜] V →L[𝕜] 𝕜`, the latter reads `ContinuousLinearMap.toBilinForm_bilinearComp`:
the continuous pull-back of `B`, read as a bilinear form, is the pull-back of the bilinear form.
Forgetting continuity also commutes with negation and scalar multiplication of forms
(`ContinuousLinearMap.toBilinForm_neg`, `ContinuousLinearMap.toBilinForm_smul`).

Koszul's formula bounds a symmetric bilinear map `S` through a coercive symmetric pairing `B`: if
`D a b c = B (S a b) (L c) + B (L b) (S a c)` is bounded by `κ ‖a‖ ‖b‖ ‖c‖` and `L` has right
inverses of norm at most `k`, then `‖S‖ ≤ 3 k κ / (2 m)`
(`TauCeti.opNorm_le_of_abs_le_of_coercive`). This is how the second derivative of an isometry
between two metrics is bounded by the derivatives of the metrics, as the Christoffel symbols are
recovered from the derivatives of a metric.
-/

public section

noncomputable section

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V W G : Type*} [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup W] [NormedSpace 𝕜 W] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

section BilinearComp

variable {V' W' : Type*} [SeminormedAddCommGroup V'] [NormedSpace 𝕜 V']
  [SeminormedAddCommGroup W'] [NormedSpace 𝕜 W']

end BilinearComp

section CompPrecompL

variable {E F H : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]

end CompPrecompL

section Invertible

variable {V' W' : Type*} [SeminormedAddCommGroup V'] [NormedSpace 𝕜 V']
  [SeminormedAddCommGroup W'] [NormedSpace 𝕜 W']

end Invertible

section PairingAdjoint

open Filter Topology

variable {B₀ : V →L[𝕜] V →L[𝕜] G}

end PairingAdjoint

section Tendsto

open Filter Topology

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

end Tendsto

section PairingFlip

variable {𝕜₂ 𝕜₃ E F H : Type*} [NontriviallyNormedField 𝕜₂] [NontriviallyNormedField 𝕜₃]
  {σ₁₃ : 𝕜 →+* 𝕜₃} {σ₂₃ : 𝕜₂ →+* 𝕜₃} [RingHomIsometric σ₁₃] [RingHomIsometric σ₂₃]
  [RingHomSurjective σ₂₃]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsNormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F] [IsNormableSpace 𝕜₂ F]
  [AddCommGroup H] [Module 𝕜₃ H] [TopologicalSpace H] [IsNormableSpace 𝕜₃ H]

end PairingFlip

end ContinuousLinearMap

namespace ContinuousLinearMap

section Semilinear₂

variable {𝕜 𝕜₂ 𝕜₃ E F G : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [NontriviallyNormedField 𝕜₃] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F] [SeminormedAddCommGroup G] [NormedSpace 𝕜₃ G]
  {σ₁₃ : 𝕜 →+* 𝕜₃} [RingHomIsometric σ₁₃]

/-- The sum `∑ i ∈ s, A (u i) (v i)` of a continuous map `A`, semilinear in each argument with
respect to isometric scalar homomorphisms (for instance sesquilinear), is bounded by
`‖A‖ * ∑ i ∈ s, ‖u i‖ * ‖v i‖`. When `u = v` is a finite orthonormal basis and `s` indexes the
whole basis, the bound is the dimension times `‖A‖`. -/
theorem norm_sum_apply_apply_le {σ₂₃ : 𝕜₂ →+* 𝕜₃} [RingHomIsometric σ₂₃] {ι : Type*}
    (s : Finset ι) (A : E →SL[σ₁₃] F →SL[σ₂₃] G) (u : ι → E) (v : ι → F) :
    ‖∑ i ∈ s, A (u i) (v i)‖ ≤ ‖A‖ * ∑ i ∈ s, ‖u i‖ * ‖v i‖ := by
  rw [Finset.mul_sum]
  exact norm_sum_le_of_le s fun i _ ↦ (A.le_opNorm₂ (u i) (v i)).trans_eq (mul_assoc _ _ _)

end Semilinear₂

section SeminormedSesq

variable {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

end SeminormedSesq

section Comp

variable {𝕜 E E' E'' F F' G H : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

end Comp

section ToLinearMap₁₂Flip

variable {𝕜 𝕜₂ 𝕜₃ : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [NontriviallyNormedField 𝕜₃] {σ₁₃ : 𝕜 →+* 𝕜₃} {σ₂₃ : 𝕜₂ →+* 𝕜₃}
  [RingHomIsometric σ₁₃] [RingHomIsometric σ₂₃]
  {E F G : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsNormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F] [IsNormableSpace 𝕜₂ F]
  [AddCommGroup G] [Module 𝕜₃ G] [TopologicalSpace G] [IsNormableSpace 𝕜₃ G]
  [IsTopologicalAddGroup G]

end ToLinearMap₁₂Flip

section ToLinearMap₁₂BilinearComp

variable {𝕜 𝕜₂ 𝕜₃ 𝕜₁' 𝕜₂' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [NontriviallyNormedField 𝕜₃] [NontriviallyNormedField 𝕜₁'] [NontriviallyNormedField 𝕜₂']
  {σ₁₃ : 𝕜 →+* 𝕜₃} {σ₂₃ : 𝕜₂ →+* 𝕜₃} {σ₁' : 𝕜₁' →+* 𝕜} {σ₁₃' : 𝕜₁' →+* 𝕜₃}
  {σ₂' : 𝕜₂' →+* 𝕜₂} {σ₂₃' : 𝕜₂' →+* 𝕜₃} [RingHomCompTriple σ₁' σ₁₃ σ₁₃']
  [RingHomCompTriple σ₂' σ₂₃ σ₂₃'] [RingHomIsometric σ₂₃] [RingHomIsometric σ₁₃']
  [RingHomIsometric σ₂₃']
  {E F G E' F' : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F] [IsNormableSpace 𝕜₂ F]
  [AddCommGroup G] [Module 𝕜₃ G] [TopologicalSpace G] [IsNormableSpace 𝕜₃ G]
  [IsTopologicalAddGroup G]
  [AddCommGroup E'] [Module 𝕜₁' E'] [TopologicalSpace E'] [IsNormableSpace 𝕜₁' E']
  [AddCommGroup F'] [Module 𝕜₂' F'] [TopologicalSpace F'] [IsNormableSpace 𝕜₂' F']

end ToLinearMap₁₂BilinearComp

section ToBilinFormBilinearComp

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]

end ToBilinFormBilinearComp

end ContinuousLinearMap

section BilinearComp

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X V W F G F' : Type*} [TopologicalSpace X]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {c : X → V →L[𝕜] W →L[𝕜] F'}

end BilinearComp

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V W G : Type*} [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup W] [NormedSpace 𝕜 W] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

namespace TauCeti

end TauCeti
