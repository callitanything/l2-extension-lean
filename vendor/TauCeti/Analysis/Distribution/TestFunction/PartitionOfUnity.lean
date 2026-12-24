/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/TestFunction/PartitionOfUnity.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Cutoff

/-!
# Finite localization of test functions

A test function is a finite sum of tests subordinate to any open cover of its support
(`TestFunction.exists_sum_subordinate`). For a finite cover with a distinguished open set `Z`,
one can separate the piece supported in `Z`
(`TestFunction.exists_add_sum_eq_of_tsupport_subset_biUnion_union`). Consequently, an additive
map on test functions that vanishes locally vanishes globally, even without continuity
(`AddMonoidHom.eq_zero_of_locally_vanishing`).

## Choosing cutoffs

Given a neighbourhood `W` of the support of a test `φ`, one can choose a cutoff equal to one
near its support whose own support still has `W` as a neighbourhood
(`TestFunction.exists_cutoff_of_mem_nhdsSet_tsupport`). Two tests on `Ω` of possibly different
orders have a common cutoff of any order equal to one near the union of their supports
(`TestFunction.exists_eventually_eq_one_nhdsSet_tsupport_union`). A family of tests on different
open sets admits a family of cutoffs equal to one on the respective supports
(`TestFunction.exists_forall_eq_one_of_mem_tsupport`). These results hold in infinite dimension
because every test function is then zero (`TestFunction.eq_zero_of_not_finiteDimensional`).

In finite dimension, let `K ⊆ Ω` be compact and `W` any neighbourhood of `K`. The following
constructions give tests on `Ω` supported in `W`, even when `W` extends outside `Ω`.

* `TestFunction.exists_cutoff_tsupport_subset` gives a real cutoff with values in `[0, 1]` equal
  to one near `K`. For values in a normed real space with `1`, use
  `TestFunction.exists_eventually_eq_one_tsupport_subset`.
* For a singleton, `TestFunction.exists_tsupport_subset_apply_eq` prescribes the value at the
  point. `TestFunction.exists_eqOn_one_tsupport_subset` gives an open neighbourhood of the point
  on which the cutoff is one.

## Dividing and multiplying tests

If `φ` is nonzero and `C^n` at each point of the closed support of a test `ψ`, there is a test
`g` of the same order with `ψ = φ g` pointwise
(`TestFunction.exists_eq_mul_of_tsupport_subset_support`). The proof takes `g = ψ / φ`.
This quotient vanishes locally off the support of `ψ`, so no regularity of `φ` is needed there
(`ContDiff.mul_inv_of_forall_notMem_tsupport`). If `φ` is
itself a test function and `φ x ≠ 0`, applying this to a cutoff supported where `φ` is nonzero
gives a test-function multiple of `φ` equal to one near `x`
(`TestFunction.exists_eventually_eq_one_and_mul_eq`).

Multiplication by a `C^n` scalar function `χ : E → 𝕜` whose closed support meets `Ω` only inside
an open set `U` sends tests on `Ω` to tests on `U`. This is `TestFunction.cutoffCLM`, a continuous
`𝕜`-linear map `𝓓^{n}(Ω, F) →L[𝕜] 𝓓^{n}(U, F)` for the LF topologies. It is used to glue
distributions and currents defined on the members of an open cover.

The decomposition multiplies by a finite smooth partition of unity on the compact support
(`IsCompact.exists_contDiff_tsupport_subset_finset_sum_eq_one`, built from Mathlib's
`SmoothPartitionOfUnity.exists_isSubordinate`), and the cutoff packages
`IsCompact.exists_contDiff_cutoff` as a test function. This is the partition-of-unity localization
of distributions described in Hörmander, *The Analysis of Linear Partial Differential Operators I*,
§2.2 (Localization).
-/

public section

open Set TopologicalSpace Filter
open scoped Distributions ContDiff Topology

namespace TestFunction

section Cutoff

variable {𝕜 E F : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  {Ω U : Opens E} {n : ℕ∞} {χ : E → 𝕜}

end Cutoff

section Localization

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

/-- A test function is a finite sum of test functions supported in members of an open cover
of its topological support. The summands are pointwise no larger in norm than the test function
itself. -/
theorem exists_sum_subordinate (φ : 𝓓^{n}(Ω, F)) {ι : Type*} (U : ι → Set E)
    (hU : ∀ i, IsOpen (U i)) (hcover : tsupport φ ⊆ ⋃ i, U i) :
    ∃ (s : Finset ι) (ψ : s → 𝓓^{n}(Ω, F)),
      (∀ i, tsupport (ψ i) ⊆ U i) ∧ ∑ i, ψ i = φ ∧ ∀ i x, ‖ψ i x‖ ≤ ‖φ x‖ := by
  classical
  by_cases hE : FiniteDimensional ℝ E
  swap
  · exact ⟨∅, isEmptyElim, isEmptyElim, by simp [eq_zero_of_not_finiteDimensional φ hE],
      isEmptyElim⟩
  obtain ⟨s, χ, hχ, hχ0, hχ1, hsum⟩ :=
    φ.hasCompactSupport.isCompact.exists_contDiff_tsupport_subset_finset_sum_eq_one hU hcover
  let ψ : s → 𝓓^{n}(Ω, F) := fun i ↦
    ⟨fun x ↦ χ i x • φ x, ((hχ i).1.of_le (by simp)).smul φ.contDiff,
      φ.hasCompactSupport.smul_left, (tsupport_smul_subset_right _ _).trans φ.tsupport_subset⟩
  refine ⟨s, ψ, fun i ↦ (tsupport_smul_subset_left _ _).trans (hχ i).2.2, ?_, fun i x ↦ ?_⟩
  · ext x
    simp only [sum_apply]
    by_cases hx : x ∈ tsupport φ
    · simp only [ψ, coe_mk, ← Finset.sum_smul, Finset.sum_coe_sort s (fun i ↦ χ i x),
        hsum x hx, one_smul]
    · simp [ψ, image_eq_zero_of_notMem_tsupport hx]
  · -- Each summand is `χ i • φ` with `0 ≤ χ i ≤ 1`.
    have hle : χ i x ≤ 1 := (Finset.single_le_sum (fun j _ ↦ hχ0 j x) i.property).trans (hχ1 x)
    simpa [ψ, norm_smul, abs_of_nonneg (hχ0 i x)] using
      mul_le_of_le_one_left (norm_nonneg (φ x)) hle

end Localization

section FiniteDimensional

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

end FiniteDimensional

section SupportCutoffs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

end SupportCutoffs

end TestFunction

namespace AddMonoidHom

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommMonoid G] {Ω : Opens E} {n : ℕ∞}

/-- An additive map on test functions vanishes if every point of the domain has an open
neighborhood on whose supported tests it vanishes. -/
theorem eq_zero_of_locally_vanishing (T : 𝓓^{n}(Ω, F) →+ G)
    (h : ∀ x ∈ Ω, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ φ : 𝓓^{n}(Ω, F), tsupport φ ⊆ U → T φ = 0) : T = 0 := by
  classical
  choose U hU hxU hT using fun x : Ω ↦ h x x.property
  ext φ
  obtain ⟨s, ψ, hψ, hsum, -⟩ := φ.exists_sum_subordinate U hU fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, φ.tsupport_subset hx⟩, hxU _⟩
  rw [← hsum, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ hT i (ψ i) (hψ i)

end AddMonoidHom
