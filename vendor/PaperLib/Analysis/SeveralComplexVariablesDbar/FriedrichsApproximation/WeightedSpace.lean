-- Modified copy of PaperLib/Analysis/SeveralComplexVariablesDbar/FriedrichsApproximation/WeightedSpace.lean from
-- https://github.com/google-deepmind/formal-papers at commit 147a587fa6107c25dde3dc9ec88d9af9872530c8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeylRegularity
public import Mathlib.MeasureTheory.Function.L2Space

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted `L²(expWeightMeasure μ φ)` API and Closed `∂̄`-Subspace

Weighted `L²(expWeightMeasure μ φ)` norm, inner-product, compactness, and local-integrability
bridges, together with the closed Hilbert subspace `Complex.weakDelBarClosedSubspace` of
distributionally `∂̄`-closed `(0, 1)`-forms and its nontriviality witnesses on `Fin 2 → ℂ`.

## Main declarations

* `Complex.norm_toLp_expWeightMeasure_sq`, `Complex.inner_toLp_expWeightMeasure`,
  `Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport`,
  `Complex.locallyIntegrable_of_integrable_norm_sq_exp_neg`,
  `Complex.locallyIntegrable_of_memLp_expWeightMeasure`,
  `Complex.integrable_sum_norm_sq_div_mul_exp_neg`,
  `Complex.memLp_conjWirtingerDeriv_expWeightMeasure`: weighted `L²(expWeightMeasure μ φ)` API.
* `Complex.weakDelBarClosedSubspace`, `Complex.weakDelBarClosedSubspace_def`,
  `Complex.isClosed_weakDelBarClosedSubspace`, `Complex.mem_weakDelBarClosedSubspace_iff`,
  `Complex.mem_weakDelBarClosedSubspace_iff_integral`,
  `Complex.conjWirtingerDeriv_mem_weakDelBarClosedSubspace`,
  `Complex.exists_mem_weakDelBarClosedSubspace_ne_zero_fin_two`,
  `Complex.exists_notMem_weakDelBarClosedSubspace_fin_two`: closed `∂̄`-subspace and witnesses.
-/

@[expose] public section

open ComplexConjugate ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory Metric Set
  TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace Complex

section MeasurableWeight
variable {E F : Type*} [MeasurableSpace E] {μ : Measure E} {φ : E → ℝ}

/-- Squared `L²` norm of `hg.toLp g` with respect to `Complex.expWeightMeasure μ φ`. -/
theorem norm_toLp_expWeightMeasure_sq [NormedAddCommGroup F] (hφ : Measurable φ) {g : E → F}
    (hg : MemLp g 2 (expWeightMeasure μ φ)) :
    ‖hg.toLp g‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
  rw [MemLp.norm_toLp_sq hg, integral_expWeightMeasure hφ]
  exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)

/-- `L²` inner product of `hg₁.toLp g₁` and `hg₂.toLp g₂` on `Complex.expWeightMeasure μ φ`. -/
theorem inner_toLp_expWeightMeasure (hφ : Measurable φ) {g₁ g₂ : E → ℂ}
    (hg₁ : MemLp g₁ 2 (expWeightMeasure μ φ)) (hg₂ : MemLp g₂ 2 (expWeightMeasure μ φ)) :
    ⟪hg₁.toLp g₁, hg₂.toLp g₂⟫_ℂ = ∫ z, conj (g₁ z) * g₂ z * Real.exp (-φ z) ∂μ := by
  rw [L2.inner_def, integral_congr_ae ((hg₁.coeFn_toLp.and hg₂.coeFn_toLp).mono fun z ⟨h₁, h₂⟩ ↦ by
    rw [h₁, h₂, RCLike.inner_apply, starRingEnd_apply, mul_comm]), integral_expWeightMeasure hφ]
  exact integral_congr_ae (.of_forall fun z ↦ by
    change (Real.exp (-φ z) : ℝ) • (conj (g₁ z) * g₂ z) = _; rw [real_smul]; ring)

end MeasurableWeight

section TopologicalWeight
variable {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [NormedAddCommGroup F] {φ : E → ℝ}

end TopologicalWeight

section FiniteCoordHelpers
variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]

end FiniteCoordHelpers

end Complex
