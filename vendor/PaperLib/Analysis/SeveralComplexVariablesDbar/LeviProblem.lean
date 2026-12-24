-- Modified copy of PaperLib/Analysis/SeveralComplexVariablesDbar/LeviProblem.lean from
-- https://github.com/google-deepmind/formal-papers at commit 147a587fa6107c25dde3dc9ec88d9af9872530c8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexHormander

import PaperLib.Analysis.SeveralComplexVariablesDbar.ExhaustionDelBar
import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviDomainProof
import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviExhaustionProof

/-!
# The Oka–Cartan–Norguet–Grauert Solution of the Levi Problem

This module registers the canonical Oka–Cartan–Norguet–Grauert Levi Problem `megatheorem`
(`Complex.okaCartanNorguet_levi_problem`) on finite-dimensional coordinate spaces `ι → ℂ`, derives
the full five-way equivalence between pseudoconvexity, smooth strictly plurisubharmonic
exhaustions, plurisubharmonic convexity, holomorphic convexity, and domains of holomorphy (both on
`ι → ℂ` and on `EuclideanSpace ℂ (Fin n)`) together with geometric, intersection, smooth `(0, 1)`
`∂̄`-exactness, and additive Cousin splitting corollaries, and proves under standard Lean axioms
the Stein
coordinate/separation properties, base cases in dimension one and on Euclidean balls, and sharpness
counterexamples on the Hartogs spherical shell.

## Main declarations

* `Complex.holomorphic_separates_points_of_open`, `Complex.holomorphic_local_coordinates_of_open`,
  `Complex.isHolomorphicallyConvex_of_isOpen_of_polynomialHull_subset`,
  `Complex.polynomialHull_subset_ball_zero`: proved under standard Lean axioms, Stein point
  separation, global holomorphic
  coordinates, and open-set (Runge) polynomial-hull convexity helpers on `ι → ℂ`.
* `Complex.levi_problem_complex_pure_zfc`, `Complex.levi_problem_fin_one_pure_zfc`,
  `Complex.levi_problem_euclideanBall_pure_zfc`,
  `Complex.levi_problem_ball_euclideanSpace_pure_zfc`: base cases under standard Lean axioms in
  dimension one and on
  open Euclidean balls.
* `Complex.not_isPseudoconvex_hartogsShell`,
  `Complex.not_hasSmoothStrictlyPshExhaustion_hartogsShell`,
  `Complex.not_isPshConvex_hartogsShell`, `Complex.not_isDomainOfHolomorphy_hartogsShell`,
  `Complex.hartogsShell_one_two_not_levi_problem`,
  `Complex.hartogsShell_euclideanSpace_not_levi_problem`: sharpness under standard Lean axioms
  counterexamples on
  the Hartogs spherical shell in `Fin 2 → ℂ` and `EuclideanSpace ℂ (Fin 2)`.
* `Complex.okaCartanNorguet_levi_problem`: the canonical Oka–Cartan–Norguet–Grauert `megatheorem`.
* `Complex.isPseudoconvex_tfae`, `Complex.isPseudoconvex_tfae_euclideanSpace`,
  `Complex.isPseudoconvex_iff_isHolomorphicallyConvex`,
  `Complex.isPseudoconvex_iff_isDomainOfHolomorphy`,
  `Complex.isHolomorphicallyConvex_iff_isDomainOfHolomorphy`,
  `Complex.isPseudoconvex_iff_hasSmoothStrictlyPshExhaustion`,
  `Complex.isPseudoconvex_iff_isPshConvex`: five-way Levi–Oka–Cartan–Thullen equivalences.
* `Complex.hasSmoothStrictlyPshExhaustion_of_isOpen_of_convex`,
  `Complex.isPseudoconvex_of_isOpen_of_convex`,
  `Complex.isPseudoconvex_of_isOpen_of_polynomialHull_subset`,
  `Complex.isDomainOfHolomorphy_of_isOpen_of_polynomialHull_subset`,
  `Complex.isHolomorphicallyConvex_of_isOpen_of_isPlurisubharmonicOn_neg_log_infDist`,
  `Complex.isDomainOfHolomorphy_of_isOpen_of_isPlurisubharmonicOn_neg_log_infDist`,
  `Complex.isPseudoconvex_iInter`, `Complex.isDomainOfHolomorphy_iInter`,
  `Complex.IsDomainOfHolomorphy.inter`,
  `Complex.exists_contDiffOn_conjWirtingerDeriv_eq_of_isPseudoconvex`,
  `Complex.IsAdditiveCousinCocycle.exists_differentiableOn_sub_eq_of_isPseudoconvex`: geometric,
  boundary-distance, intersection, smooth `(0, 1)` `∂̄`-exactness, and additive Cousin corollaries.
-/

@[expose] public section

open Metric Set
open scoped ContDiff

namespace Complex

/-! ### Part A: standard Lean axioms Stein Properties, Base Cases, and Hartogs Shell
Counterexamples -/

section SteinProperties

end SteinProperties

section StandardAxiomsBaseCases

end StandardAxiomsBaseCases

section HartogsShellCounterexamples

end HartogsShellCounterexamples

/-! ### Part B: The Oka–Cartan–Norguet–Grauert Megatheorem and Corollaries -/

section LeviProblemMegatheorem

/-- **Oka–Cartan–Norguet–Grauert Solution of the Levi Problem** (Oka 1942, 1953; Norguet 1954;
Bremermann 1954; Grauert 1958, *Ann. of Math.* 68, 460–472; Hörmander 1965, Theorem 4.2.8).
Every plurisubharmonically convex open subset `Ω ⊆ ι → ℂ` (`ι` finite) is a domain of holomorphy
and admits a `C^∞` strictly plurisubharmonic exhaustion function. -/
theorem okaCartanNorguet_levi_problem {ι : Type*} [Fintype ι]
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) (hpsh : IsPshConvex Ω) :
    IsDomainOfHolomorphy Ω ∧ HasSmoothStrictlyPshExhaustion Ω := by
  have hexh : HasSmoothStrictlyPshExhaustion Ω :=
    hasSmoothStrictlyPshExhaustion_of_isPshConvex hΩ hpsh
  exact ⟨isDomainOfHolomorphy_of_hasSmoothStrictlyPshExhaustion hexh, hexh⟩

/-- **Five-way Levi–Oka–Cartan–Thullen equivalence on `ι → ℂ`**: for any open subset `Ω ⊆ ι → ℂ`
(`ι` finite), pseudoconvexity, existence of a smooth strictly plurisubharmonic exhaustion,
plurisubharmonic convexity, holomorphic convexity, and being a domain of holomorphy are all
equivalent. -/
theorem isPseudoconvex_tfae {ι : Type*} [Fintype ι] {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) :
    List.TFAE [IsPseudoconvex Ω, HasSmoothStrictlyPshExhaustion Ω, IsPshConvex Ω,
      IsHolomorphicallyConvex Ω, IsDomainOfHolomorphy Ω] := by
  tfae_have 2 → 1 := HasSmoothStrictlyPshExhaustion.isPseudoconvex
  tfae_have 1 → 3 := IsPseudoconvex.isPshConvex
  tfae_have 3 → 2 := fun h ↦ (okaCartanNorguet_levi_problem hΩ h).2
  tfae_have 3 → 5 := fun h ↦ (okaCartanNorguet_levi_problem hΩ h).1
  tfae_have 5 → 4 := IsDomainOfHolomorphy.isHolomorphicallyConvex
  tfae_have 4 → 3 := fun h ↦ h.isPshConvex hΩ
  tfae_finish

/-- An open subset `Ω ⊆ ι → ℂ` (`ι` finite) is pseudoconvex if and only if it admits a smooth
strictly plurisubharmonic exhaustion. -/
theorem isPseudoconvex_iff_hasSmoothStrictlyPshExhaustion {ι : Type*} [Fintype ι] {Ω : Set (ι → ℂ)}
    (hΩ : IsOpen Ω) : IsPseudoconvex Ω ↔ HasSmoothStrictlyPshExhaustion Ω :=
  (isPseudoconvex_tfae hΩ).out 1 2

/-- Every geometrically `ℝ`-convex open subset `Ω ⊆ ι → ℂ` (`ι` finite) admits a smooth strictly
plurisubharmonic exhaustion. -/
theorem hasSmoothStrictlyPshExhaustion_of_isOpen_of_convex {ι : Type*} [Fintype ι]
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) :
    HasSmoothStrictlyPshExhaustion Ω :=
  ((isPseudoconvex_tfae hΩ).out 4 2).mp (isHolomorphicallyConvex_of_isOpen_of_convex hΩ hconv)

/-- **Global smooth `(0, 1)` `∂̄`-exactness on pseudoconvex domains (no `L²` growth condition).**
Every `C^∞` `∂̄`-closed `(0, 1)`-family `f` on a pseudoconvex open set `Ω ⊆ ι → ℂ` (`ι` finite)
admits a `C^∞` primitive `u` on `Ω` solving `∂u / ∂(conj z_j) = f j` pointwise on `Ω`. -/
theorem exists_contDiffOn_conjWirtingerDeriv_eq_of_isPseudoconvex
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Set (ι → ℂ)} (hΩ : IsPseudoconvex Ω)
    {f : ι → (ι → ℂ) → ℂ} (hf_sm : ∀ j, ContDiffOn ℝ ∞ (f j) Ω) (hf_cl : IsDelBarClosedOn f Ω) :
    ∃ u : (ι → ℂ) → ℂ,
      ContDiffOn ℝ ∞ u Ω ∧
      ∀ z ∈ Ω, ∀ j : ι, TauCeti.conjWirtingerDeriv u z (Pi.single j 1) = f j z :=
  exists_contDiffOn_conjWirtingerDeriv_eq_of_exhaustion
    ((isPseudoconvex_iff_hasSmoothStrictlyPshExhaustion hΩ.isOpen).mp hΩ) hf_sm hf_cl

/-- **Additive Cousin splitting (Cousin's first problem) on pseudoconvex domains.** Every `ℂ`-valued
additive Cousin `1`-cocycle on an open cover of a pseudoconvex open set `Ω ⊆ ι → ℂ` (`ι` finite)
splits holomorphically. -/
theorem IsAdditiveCousinCocycle.exists_differentiableOn_sub_eq_of_isPseudoconvex
    {ι A : Type*} [Fintype ι]
    {Ω : Set (ι → ℂ)} (hΩ : IsPseudoconvex Ω)
    {U : A → Set (ι → ℂ)} (hU_open : ∀ α, IsOpen (U α)) (hU_sub : ∀ α, U α ⊆ Ω)
    (hcover : Ω ⊆ ⋃ α, U α) {g : A → A → (ι → ℂ) → ℂ} (hg : IsAdditiveCousinCocycle U g) :
    ∃ h : A → (ι → ℂ) → ℂ, (∀ α, DifferentiableOn ℂ (h α) (U α)) ∧
      ∀ α β, ∀ z ∈ U α ∩ U β, h β z - h α z = g α β z := by
  classical
  exact hg.exists_differentiableOn_sub_eq_of_dbar_exact hΩ.isOpen
    (fun _ hf_sm hf_cl ↦
      exists_contDiffOn_conjWirtingerDeriv_eq_of_isPseudoconvex hΩ hf_sm hf_cl)
    hU_open hU_sub hcover

end LeviProblemMegatheorem

end Complex
