/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
-- Modified copy of PaperLib/Analysis/SeveralComplexVariablesDbar/BargmannExtension.lean from
-- https://github.com/google-deepmind/formal-papers at commit 147a587fa6107c25dde3dc9ec88d9af9872530c8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeylRegularity
public import TauCeti.Analysis.Complex.Wirtinger.LeviForm

import PaperLib.Analysis.SeveralComplexVariablesDbar.WeightedKohnMorrey.Adjoint
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Sharp Bargmann–Fock Optimality and Weighted `L²` Hyperplane Extension

Multivariate Bargmann–Fock weight
`PaperLib.Analysis.SeveralComplexVariablesDbar.bargmannFockWeight κ z = κ * ∑ j, ‖z j‖ ^ 2` on
`ι → ℂ`, Gaussian integrability and exact coordinate second moment (`0 < κ`), sharp `κ⁻¹` lower
bound for distributional `∂̄`-solutions (`Complex.HasWeakDelBarOn`) attained by
`z ↦ conj (z j₀)` across arbitrary finite index sets `ι` and additive Haar measures `μ`,
coordinate splitting
`PaperLib.Analysis.SeveralComplexVariablesDbar.optionPiCLE ι : (Option ι → ℂ) ≃L[ℂ] ℂ × (ι → ℂ)`,
and the Ohsawa–Takegoshi / Berndtsson hyperplane extension reduction from a global smooth weighted
`L²` `∂̄`-solver (compatibility `Complex.IsDelBarClosedOn`, curvature via `TauCeti.leviForm`).
All results in this module are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.SeveralComplexVariablesDbar.bargmannFockWeight`: multivariate Bargmann–Fock
  quadratic weight `κ * ∑ j, ‖z j‖ ^ 2`.
* `PaperLib.Analysis.SeveralComplexVariablesDbar.optionPiCLE`: continuous `ℂ`-linear equivalence
  `(Option ι → ℂ) ≃L[ℂ] ℂ × (ι → ℂ)`.
* `PaperLib.Analysis.SeveralComplexVariablesDbar.optionPiHaarMeasure`: product Haar measure on
  `Option ι → ℂ` pushed forward from `(volume : Measure ℂ).prod μ'`.

## Main results

* `PaperLib.Analysis.SeveralComplexVariablesDbar.wirtingerDeriv_bargmannFockWeight`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.leviForm_bargmannFockWeight`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.re_leviForm_bargmannFockWeight_self`: Wirtinger
  derivative and `TauCeti.leviForm` of `bargmannFockWeight`.
* `PaperLib.Analysis.SeveralComplexVariablesDbar.integrable_exp_neg_bargmannFockWeight`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.integral_exp_neg_bargmannFockWeight_pos`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.integrable_norm_sq_mul_exp_neg_bargmannFockWeight`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.contDiff_conj_eval`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.hasWeakDelBarOn_conj_eval_single`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.mul_integral_norm_sq_exp_neg_bargmannFockWeight`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.le_integral_norm_sq_of_weak_delBar_bargmannFock`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.exists_bargmannFock_sharp_extremizer`:
  Gaussian integrability, exact coordinate second moment, sharp `κ⁻¹` lower bound, and universal
  extremizer `z ↦ conj (z j₀)`.
* `PaperLib.Analysis.SeveralComplexVariablesDbar.leviForm_comp_optionPiCLE`,
  `PaperLib.Analysis.SeveralComplexVariablesDbar.re_leviForm_comp_optionPiCLE_self_ge`, and
  `exists_differentiable_hyperplane_extension_of_dbar_solver` (under
  `PaperLib.Analysis.SeveralComplexVariablesDbar`): Levi-form pullback and Ohsawa–Takegoshi /
  Berndtsson hyperplane extension reduction from a global smooth weighted `L²` `∂̄`-solver on
  `Option ι → ℂ` (discharged unconditionally in
  `PaperLib.Analysis.SeveralComplexVariablesDbar.HormanderL2`).

## References

* V. Bargmann (1961), "On a Hilbert space of analytic functions and an associated integral
  transform, Part I", *Comm. Pure Appl. Math.*, DOI `10.1002/cpa.3160140303`.
* L. Hörmander (1965), "L² estimates and existence theorems for the ∂̄ operator",
  *Acta Math.* 113, 89–152, DOI `10.1007/bf02391775`.
* T. Ohsawa and K. Takegoshi (1987), "On the extension of L² holomorphic functions",
  *Math. Z.* 195, 197–204, DOI `10.1007/BF01166457`.
* G. B. Folland (1989), *Harmonic Analysis in Phase Space*, Princeton Univ. Press,
  DOI `10.1515/9781400882427`.
* B. Berndtsson (1996), "The extension theorem of Ohsawa–Takegoshi and the theorem of
  Donnelly–Fefferman", *Ann. Inst. Fourier (Grenoble)* 46(4), 1083–1094, DOI `10.5802/aif.1541`.
* T. Ohsawa (2015), *L2 Approaches in Several Complex Variables*, Springer, Tokyo,
  ISBN 978-4-431-55746-3, DOI `10.1007/978-4-431-55747-0`.
-/

public section

open ComplexConjugate Filter Finset MeasureTheory Set TauCeti
open scoped ContDiff Topology

namespace PaperLib.Analysis.SeveralComplexVariablesDbar

open Complex

section BargmannFockWeight
variable {ι : Type*} [Fintype ι]

/-- Multivariate Bargmann–Fock quadratic weight `φ_κ(z) = κ * ∑ j : ι, ‖z j‖ ^ 2` on `ι → ℂ`. -/
noncomputable def bargmannFockWeight (κ : ℝ) (z : ι → ℂ) : ℝ := κ * ∑ j : ι, ‖z j‖ ^ 2

/-- Defining formula for `PaperLib.Analysis.SeveralComplexVariablesDbar.bargmannFockWeight`. -/
theorem bargmannFockWeight_def (κ : ℝ) (z : ι → ℂ) : bargmannFockWeight κ z = κ * ∑ j, ‖z j‖ ^ 2 :=
  by rfl

/-- Smoothness (`C^n` over `ℝ`) of
`PaperLib.Analysis.SeveralComplexVariablesDbar.bargmannFockWeight κ`. -/
theorem contDiff_bargmannFockWeight {n : WithTop ℕ∞} (κ : ℝ) :
    ContDiff ℝ n (bargmannFockWeight (ι := ι) κ) :=
  contDiff_const.mul (.sum fun j _ ↦ (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ _ j))

/-- The Levi form of `PaperLib.Analysis.SeveralComplexVariablesDbar.bargmannFockWeight κ` is
`(v, w) ↦ κ * ∑ j, conj (v j) * w j`. -/
theorem leviForm_bargmannFockWeight (κ : ℝ) (z v w : ι → ℂ) :
    leviForm (bargmannFockWeight κ) z v w = (κ : ℂ) * ∑ j : ι, conj (v j) * w j := by
  have hc2 : ∀ j ∈ (Finset.univ : Finset ι),
      ContDiffAt ℝ 2 (fun y : ι → ℂ ↦ ‖y j‖ ^ 2) z := fun j _ ↦
    ((contDiff_norm_sq ℂ).comp (contDiff_apply ℝ (fun _ : ι ↦ ℂ) j)).contDiffAt
  rw [show bargmannFockWeight (ι := ι) κ = κ • ∑ j : ι, fun y : ι → ℂ ↦ ‖y j‖ ^ 2 by
    ext y; simp [bargmannFockWeight], leviForm_smul, leviForm_sum Finset.univ hc2]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  congr 1; refine sum_congr rfl fun j _ ↦ ?_
  let pj : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j
  change leviForm ((fun ζ : ℂ ↦ ‖ζ‖ ^ 2) ∘ pj) z v w = _
  rw [leviForm_comp_apply (contDiff_norm_sq ℂ).contDiffAt (pj.contDiff (n := 2)).contDiffAt,
    pj.fderiv, leviForm_norm_sq]; simp [pj, mul_comm]

/-- On the diagonal, `(TauCeti.leviForm (bargmannFockWeight κ) z v v).re = κ * ∑ j, ‖v j‖ ^ 2`. -/
theorem re_leviForm_bargmannFockWeight_self (κ : ℝ) (z v : ι → ℂ) :
    (leviForm (bargmannFockWeight κ) z v v).re = κ * ∑ j : ι, ‖v j‖ ^ 2 := by
  rw [leviForm_bargmannFockWeight, show (∑ j : ι, conj (v j) * v j) = ↑(∑ j : ι, ‖v j‖ ^ 2) by
    rw [ofReal_sum]; exact sum_congr rfl fun j _ ↦ by rw [mul_comm, mul_conj, normSq_eq_norm_sq],
    ← ofReal_mul, ofReal_re]

end BargmannFockWeight

section BargmannFockMomentsAndSharpness

end BargmannFockMomentsAndSharpness

section OptionPiSplitting

section BasicOptionPiCLE
variable {ι : Type*}

end BasicOptionPiCLE

variable {ι : Type*} [Fintype ι]

end OptionPiSplitting

section OptionPiMeasure

end OptionPiMeasure

/-! ### Hyperplane Extension Reduction from Weighted L² ∂̄-Solvability -/

section HyperplaneExtensionReduction

end HyperplaneExtensionReduction

end PaperLib.Analysis.SeveralComplexVariablesDbar
