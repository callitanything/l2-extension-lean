/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/IteratedFDeriv/Prod.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Iterated derivatives in one variable of a product

The iterated derivative of a slice `x ↦ f (p, x)` is the total iterated derivative of `f`
restricted to directions in the second factor, and likewise for a slice `p ↦ f (p, x)` in the
first factor. Consequently these partial derivatives vary continuously in both variables when `f`
is sufficiently differentiable. This gives the joint derivative continuity needed for smooth
families in function spaces.

The same holds for the iterated derivatives of `x ↦ F (x, p.2)` in the first variable of a `C^n`
map `F` on an open subset `W` of `E × P`: they are continuous in `p` on `W`
(`ContDiffOn.continuousOn_iteratedFDeriv_partial`). The first derivative is itself `C^m` on
`W` when `F` is `C^(m+1)` (`ContDiffOn.fderiv_partial_of_isOpen`), and the `k`-th derivative is
`C^m` on `W` when `k + m ≤ n` (`ContDiffOn.contDiffOn_iteratedFDeriv_partial`). More generally,
if a family `g : Q → E → G` indexed by a bare topological space `Q` agrees locally on `Q × s` (for
a set `s` with unique derivatives) with `F (·, ξ q)` for a map `F` that is `C^n` at
`(z₀, ξ q₀)` and a continuous parameter map `ξ`, its iterated derivatives within `s` through
order `n` are jointly continuous at `(q₀, z₀)`
(`ContDiffAt.continuousAt_iteratedFDerivWithin_partial`). Joint continuity of these partial
derivatives is the hypothesis for differentiating under an integral
over a compact parameter space without differentiable structure.

The within-set versions require unique derivatives only on the product,
so they also handle coordinate domains of manifolds with boundary or corners.

For a function `g` on a normed space `E` and a normed algebra `A`, the product
`z ↦ z.2 * g z.1` on `E × A` is linear in its second variable. By the Leibniz rule, its `k`-th
iterated derivative has norm at most `‖z.2‖ ‖D^k g (z.1)‖ + k ‖D^(k-1) g (z.1)‖`
(`TauCeti.norm_iteratedFDeriv_snd_mul_comp_fst_le`). The fibrewise multiplication
`z ↦ (z.1, z.2 * g z.1)` therefore has `k`-th iterated derivative of norm at most the maximum of `1`
and this bound when `1 ≤ k` (`TauCeti.norm_iteratedFDeriv_fst_prodMk_snd_mul_comp_fst_le`). If
`‖z.2‖ ≤ Θ` and the derivatives of `g` of order at most `k` are bounded by `C ≥ 1`, this is at most
`(Θ + k) C` (`TauCeti.norm_iteratedFDeriv_fst_prodMk_snd_mul_comp_fst_le_of_le`).
-/

public section

namespace ContDiffOn

open Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞} {f : P × E → F} {s : Set P} {t : Set E}

end ContDiffOn

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞} {f : P × E → F}

namespace ContDiffAt

variable {p : P} {x : E}

end ContDiffAt

namespace ContDiff

end ContDiff

end

namespace TauCeti

section Product

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]

end Product

end TauCeti

section PartialDerivatives

/-! ### Partial derivatives in the first variable on an open set -/

universe u v

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type u} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

namespace TauCeti

end TauCeti

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P] {W : Set (E × P)}

/-- **Partial derivatives in the first variable.** If `F` is `C^(m+1)` on an open set
`W ⊆ E × P`, then the derivative of `x ↦ F (x, p.2)` at `p.1` is `C^m` in `p` on `W`. -/
theorem ContDiffOn.fderiv_partial_of_isOpen {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {F : E × P → G} {m : WithTop ℕ∞} (hF : ContDiffOn 𝕜 (m + 1) F W)
    (hW : IsOpen W) :
    ContDiffOn 𝕜 m (fun p : E × P ↦ fderiv 𝕜 (fun x ↦ F (x, p.2)) p.1) W := by
  intro p hp
  have hFp : ContDiffAt 𝕜 (m + 1) (fun q : (E × P) × E ↦ F (q.2, q.1.2)) (p, p.1) :=
    (hF.contDiffAt (hW.mem_nhds hp)).comp (p, p.1) (by fun_prop)
  exact (ContDiffAt.fderiv (f := fun (q : E × P) (x : E) ↦ F (x, q.2)) hFp contDiffAt_fst
    le_rfl).contDiffWithinAt

/-- **Smoothness of iterated partial derivatives.** If `F` is `C^n` on an open set
`W ⊆ E × P` and `k + m ≤ n`, then the `k`-th derivative of `x ↦ F (x, p.2)` at `p.1` is `C^m` in
`p` on `W`. -/
theorem ContDiffOn.contDiffOn_iteratedFDeriv_partial {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {F : E × P → G} {n m : WithTop ℕ∞} (hF : ContDiffOn 𝕜 n F W)
    (hW : IsOpen W) {k : ℕ} (hkm : k + m ≤ n) :
    ContDiffOn 𝕜 m (fun p : E × P ↦ iteratedFDeriv 𝕜 k (fun x ↦ F (x, p.2)) p.1) W := by
  induction k generalizing m with
  | zero =>
    have h : (fun p : E × P ↦ iteratedFDeriv 𝕜 0 (fun x ↦ F (x, p.2)) p.1) =
        (continuousMultilinearCurryFin0 𝕜 E G).symm ∘ F := by
      ext p
      simp
    rw [h]
    exact (continuousMultilinearCurryFin0 𝕜 E G).symm.contDiff.comp_contDiffOn
      (hF.of_le (by simpa using hkm))
  | succ k ih =>
    -- The `(k+1)`-th derivative uncurries the derivative of the `k`-th one.
    have hD := ContDiffOn.fderiv_partial_of_isOpen
      (ih (m := m + 1) (by push_cast at hkm; rwa [add_comm m, ← add_assoc])) hW
    refine ((continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (k + 1) ↦ E) G).symm.contDiff
      |>.comp_contDiffOn hD).congr fun p _ ↦ ?_
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, Function.comp_apply]

/-- **Continuity of iterated partial derivatives.** If `F` is `C^n` on an open set `W ⊆ E × P`,
then for every `k ≤ n` the `k`-th derivative of `x ↦ F (x, p.2)` at `p.1` is continuous in `p`
on `W`. -/
theorem ContDiffOn.continuousOn_iteratedFDeriv_partial {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {F : E × P → G} {n : WithTop ℕ∞} (hF : ContDiffOn 𝕜 n F W) (hW : IsOpen W)
    {k : ℕ} (hk : (k : WithTop ℕ∞) ≤ n) :
    ContinuousOn (fun p : E × P ↦ iteratedFDeriv 𝕜 k (fun x ↦ F (x, p.2)) p.1) W :=
  (hF.contDiffOn_iteratedFDeriv_partial hW (m := 0) (by simpa using hk)).continuousOn

end PartialDerivatives
