/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen,
Giada Franz, Riccardo Brasca
-/
-- Modified copy of TauCeti/Analysis/Calculus/DerivativeTest.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.Calculus.SecondDerivative

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.Sign
import TauCeti.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Necessary and strict derivative tests

This file records necessary versions of Mathlib's sufficient second-derivative tests. At a local
maximum of a continuous real-valued function, the value `deriv (deriv g) t₀` is nonpositive; at a
local minimum it is nonnegative. On a real normed space the same holds for every diagonal entry
`fderiv ℝ (fderiv ℝ f) x w w` of the Hessian of a function differentiable near a local extremum.
At either kind of extremum,
a direction with zero diagonal Hessian value lies in the kernel of the Hessian.

It also strengthens the conclusion of Mathlib's sufficient second-derivative test: at a critical
point `x₀` with `deriv (deriv f) x₀ > 0` the function has a *strict* local minimum,
`f x₀ < f x` for `x ≠ x₀` near `x₀`, and dually for `deriv (deriv f) x₀ < 0`. Strictness is what
the stability of an equilibrium at a minimum of the energy needs. This goes through a strict
version of Mathlib's first-derivative test `isLocalMin_of_sign_deriv`. When `deriv f` is continuous
on an order-connected set `I`, vanishes at `α ∈ I` with `0 < deriv (deriv f) α`, and vanishes
nowhere else on `I`, connectedness propagates the local sign of `deriv f` to all of `I`; when `f`
is also continuous on `I`, this yields global strict antitonicity to the left of `α` and strict
monotonicity to the right of `α`.

It also records the one-sided first-derivative tests at an endpoint: a function with a local
maximum on `Iic a` at `a` (a maximum *from the left*) has nonnegative left derivative there, and
dually for minima and for maxima and minima from the right on `Ici a`. The maximum from the left
is the time-direction step of the parabolic maximum principle, where the maximum may sit on the
top of the space-time cylinder. The same test along the inward ray `t ↦ x - t • e` turns a lower
bound on difference quotients into a lower bound on a directional derivative, which is the last
step of Hopf's boundary-point lemma.

The finite-dimensional strict second-derivative test is adapted from Giada Franz's
ForTauCeti formalization, with topology compatibility repairs by Riccardo Brasca.

## Main declarations

* `IsLocalMaxOn.hasDerivWithinAt_Iic_nonneg`: the left derivative at a maximum from the left is
  nonnegative.
* `IsLocalMinOn.hasDerivWithinAt_Iic_nonpos`, `IsLocalMaxOn.hasDerivWithinAt_Ici_nonpos`,
  `IsLocalMinOn.hasDerivWithinAt_Ici_nonneg`: the dual endpoint tests.
* `TauCeti.eventually_lt_of_sign_deriv`: the strict first-derivative test.
* `TauCeti.eventually_nhdsGT_lt_of_deriv_pos`: its right-hand half, for a function with positive
  derivative just to the right of `x₀`.
* `TauCeti.eventually_lt_of_deriv_deriv_pos`, `TauCeti.eventually_gt_of_deriv_deriv_neg`: the
  strict second-derivative tests.
* `TauCeti.sign_deriv_eq_sign_sub`, `TauCeti.strictAntiOn_Iic_of_deriv_ne_zero`,
  `TauCeti.strictMonoOn_Ici_of_deriv_ne_zero`: global sign of `deriv f` and strict monotonicity on
  each side of a unique nondegenerate critical point on an order-connected set.
* `ContDiffAt.eventually_lt_of_fderiv_eq_zero_of_fderiv_fderiv_pos`: the strict test for a
  positive-definite Hessian on a finite-dimensional real normed space.
* `TauCeti.deriv_deriv_nonpos_of_isLocalMax`: the local-maximum version.
* `TauCeti.deriv_deriv_nonneg_of_isLocalMin`: the local-minimum version.
* `TauCeti.fderiv_fderiv_self_nonpos_of_isLocalMax` /
  `TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin`: the Hessian is negative (resp. positive)
  semidefinite on the diagonal at a local maximum (resp. minimum).
* `IsLocalMin.isPosSemidef_fderiv_fderiv`: the Hessian is positive semidefinite.
* `IsLocalExtr.fderiv_fderiv_apply_self_eq_zero_iff`: zero diagonal directions are precisely
  the kernel directions at either kind of local extremum.
* `TauCeti.hasDerivAt_zero_of_isLocalExtr_of_fderiv_eq`: a vanishing derivative from
  coupled partial-derivative identities at a local extremum.
* `TauCeti.le_fderiv_of_le_sub`: a lower bound `g t ≤ f x - f (x - t • e)` for small `t > 0`
  bounds the directional derivative `fderiv ℝ f x e` below by the right derivative of `g` at `0`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 6.30.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

namespace TauCeti

open Topology

/-- **Necessary second-derivative test.** At a local maximum of a continuous function
`g : ℝ → ℝ`, the value `deriv (deriv g) t₀` is nonpositive. -/
theorem deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} {t₀ : ℝ}
    (hg : ContinuousAt g t₀) (hmax : IsLocalMax g t₀) :
    deriv (deriv g) t₀ ≤ 0 := by
  by_contra h
  rw [not_le] at h
  have hd : deriv g t₀ = 0 := hmax.deriv_eq_zero
  have hmin : IsLocalMin g t₀ := isLocalMin_of_deriv_deriv_pos h hd hg
  -- Being both a local minimum and a local maximum, `g` is eventually constant near `t₀`.
  have hconst : g =ᶠ[𝓝 t₀] fun _ => g t₀ := by
    filter_upwards [hmax, hmin] with y hy hy' using le_antisymm hy hy'
  have hderiv : deriv g =ᶠ[𝓝 t₀] fun _ => (0 : ℝ) := by
    filter_upwards [hconst.deriv] with y hy
    simpa using hy
  have hzero : deriv (deriv g) t₀ = 0 := by
    rw [hderiv.deriv_eq]; simp
  linarith

/-- **Necessary second-derivative test, minimum version.** At a local minimum of a continuous
function `g : ℝ → ℝ`, the value `deriv (deriv g) t₀` is nonnegative. -/
theorem deriv_deriv_nonneg_of_isLocalMin {g : ℝ → ℝ} {t₀ : ℝ}
    (hg : ContinuousAt g t₀) (hmin : IsLocalMin g t₀) :
    0 ≤ deriv (deriv g) t₀ := by
  have := deriv_deriv_nonpos_of_isLocalMax (g := -g) hg.neg hmin.neg
  simpa using this

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}

/-- At a local minimum of a function differentiable near `x`, every diagonal Hessian entry
is nonnegative. If the first derivative is not differentiable at `x`, the Hessian is zero by
Mathlib's convention for the totalized derivative. -/
theorem fderiv_fderiv_self_nonneg_of_isLocalMin
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hmin : IsLocalMin f x)
    (w : E) : 0 ≤ fderiv ℝ (fderiv ℝ f) x w w := by
  by_cases hD : DifferentiableAt ℝ (fderiv ℝ f) x
  · let a : ℝ → E := fun t ↦ x + t • w
    have ha (t : ℝ) : HasDerivAt a w t := by
      simpa only [a, id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add x
    have ha0 : a 0 = x := by simp only [a, zero_smul, add_zero]
    have hsecond : deriv (deriv (f ∘ a)) 0 = fderiv ℝ (fderiv ℝ f) x w w := by
      simpa only [a, Function.comp_def, zero_smul, add_zero] using
        (DifferentiableAt.hasDerivAt_deriv_comp_add_smul
          (x := x) (t := (0 : ℝ)) (y := w) (by simpa using hD)
          (by simpa using hf)).deriv
    have hminA : IsLocalMin f (a 0) := ha0.symm ▸ hmin
    have hc : ContinuousAt f (a 0) := ha0.symm ▸ hf.self_of_nhds.continuousAt
    have h := deriv_deriv_nonneg_of_isLocalMin (hc.comp (ha 0).continuousAt)
      (hminA.comp_continuous (ha 0).continuousAt)
    rwa [hsecond] at h
  · simp [fderiv_zero_of_not_differentiableAt hD]

/-- At a local maximum of a function differentiable near `x`, every diagonal Hessian entry
is nonpositive. -/
theorem fderiv_fderiv_self_nonpos_of_isLocalMax
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hmax : IsLocalMax f x)
    (w : E) : fderiv ℝ (fderiv ℝ f) x w w ≤ 0 := by
  have h := fderiv_fderiv_self_nonneg_of_isLocalMin (hf.mono fun _ hy ↦ hy.neg) hmax.neg w
  rw [fderiv_fderiv_neg] at h
  simpa only [neg_apply, neg_nonneg] using h

end NormedSpace

section Variation

open Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Variation

end TauCeti

namespace ContDiffAt

open Filter Metric Set Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end ContDiffAt
