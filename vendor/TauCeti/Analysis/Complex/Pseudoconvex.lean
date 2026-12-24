/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/Pseudoconvex.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Complex.LeviForm.Basic
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Strict plurisubharmonicity, strong `q`-pseudoconvexity and the Morse index

Let `f` be a real function on a complex vector space `V` of complex dimension `n`. The function
is **strictly plurisubharmonic** at `x` if its Levi form `TauCeti.leviForm f x` is positive
definite, and **strongly `q`-pseudoconvex** at `x` if the Levi form is positive definite on some
complex subspace of dimension at least `n - q`; here positivity means that the real part of the
Levi diagonal is positive. When `f` is `C²` the Levi form is Hermitian (`TauCeti.isSymm_leviForm`),
and this says that it has at least `n - q` positive eigenvalues. With this convention, which counts
positive directions at the point itself, strong `0`-pseudoconvexity is strict plurisubharmonicity.
In the Andreotti–Grauert convention, which counts `n - q + 1` positive directions, it is strong
`(q + 1)`-convexity.

The main result bounds the real Morse index: if `f` is strongly `q`-pseudoconvex at `x`, then the
negative index of inertia of the real Hessian of `f` at `x` is at most `n + q`; in particular a
strictly plurisubharmonic function has Morse index at most `n`. The linear-algebraic input is
`LinearMap.BilinForm.sigNeg_add_finrank_le_of_re_leviForm_pos`. Both conditions are preserved
by restriction along holomorphic immersions and by post-composition with increasing convex
functions of one real variable, and strict plurisubharmonicity is preserved by sums.

Strong `q`-pseudoconvexity is stable under `C²` perturbations. For a fixed positive complex
subspace this follows by testing the Levi diagonal on its compact real unit sphere. Consequently
the bilinear forms with at least `dim_ℂ V - q` positive directions form an open set. If the
second derivative of `f` varies continuously on a set `U`, its distance from the complement of
this open set gives a continuous positive tolerance on `U` within which every perturbation remains
strongly `q`-pseudoconvex.

## Main definitions

* `TauCeti.IsStrictlyPlurisubharmonicAt f x`: the Levi form of `f` at `x` is positive definite.
* `TauCeti.IsStronglyPseudoconvexAt q f x`: the Levi form of `f` at `x` is positive definite on a
  complex subspace of codimension at most `q`.

## Main results

* `TauCeti.isStrictlyPlurisubharmonicAt_iff_hessianQuadraticForm`: strict plurisubharmonicity
  is positivity of `Hess f(v, v) + Hess f(I • v, I • v)`.
* `TauCeti.isStronglyPseudoconvexAt_zero_iff`: strong `0`-pseudoconvexity is strict
  plurisubharmonicity.
* `TauCeti.IsStronglyPseudoconvexAt.morseIndex_le`: the index bound `λ ≤ n + q`.
* `TauCeti.IsStrictlyPlurisubharmonicAt.morseIndex_le`: the index bound `λ ≤ n`.
* `TauCeti.IsStronglyPseudoconvexAt.comp`, `TauCeti.IsStrictlyPlurisubharmonicAt.comp`:
  restriction along a holomorphic map with injective derivative.
* `TauCeti.IsStronglyPseudoconvexAt.scalar_comp`,
  `TauCeti.IsStrictlyPlurisubharmonicAt.scalar_comp`: post-composition with a function `φ` with
  `φ' > 0` and `φ'' ≥ 0`.
* `TauCeti.isOpen_setOf_re_leviForm_posOnSubspace`: having an admissible Levi-positive complex
  subspace is open on continuous bilinear forms.
* `TauCeti.exists_continuousOn_pos_forall_isStronglyPseudoconvexAt`: strong
  `q`-pseudoconvexity is open in the fine `C²` topology, with a varying positive tolerance.

## References

* J. Milnor, *Morse Theory*, Princeton University Press, 1963, Section 7.
* R. Hain, *Notes on the Morse theory of complex manifolds*, Section 2.
* A. Andreotti and H. Grauert, *Théorèmes de finitude pour la cohomologie des espaces complexes*,
  Bull. Soc. Math. France 90 (1962).
-/

public section

open Complex Function Metric Module Set Topology

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {f g : V → ℝ} {x : V} {q r : ℕ}

/-- A real function `f` is **strictly plurisubharmonic** at `x` if its Levi form at `x` is
positive definite: `0 < Re (leviForm f x v v)` for every `v ≠ 0`. For `C²` functions the Levi
form is Hermitian, so its diagonal is real. -/
def IsStrictlyPlurisubharmonicAt (f : V → ℝ) (x : V) : Prop :=
  ∀ v : V, v ≠ 0 → 0 < (leviForm f x v v).re

/-- The defining property of strict plurisubharmonicity. -/
theorem isStrictlyPlurisubharmonicAt_iff :
    IsStrictlyPlurisubharmonicAt f x ↔ ∀ v : V, v ≠ 0 → 0 < (leviForm f x v v).re :=
  Iff.rfl

/-- **Restriction along a holomorphic immersion.** If `f` is strictly plurisubharmonic at `g b`
and the complex derivative of the holomorphic map `g` at `b` is injective, then `f ∘ g` is
strictly plurisubharmonic at `b`. -/
theorem IsStrictlyPlurisubharmonicAt.comp {f : V → ℝ} {g : W → V} {b : W}
    (h : IsStrictlyPlurisubharmonicAt f (g b)) (hf : ContDiffAt ℝ 2 f (g b))
    (hg : ContDiffAt ℂ 2 g b) (hg' : Injective (fderiv ℂ g b)) :
    IsStrictlyPlurisubharmonicAt (f ∘ g) b := fun v hv ↦ by
  rw [leviForm_comp_apply hf hg]
  exact h _ ((map_ne_zero_iff _ hg').2 hv)

/-! ### Perturbation openness -/

end TauCeti
