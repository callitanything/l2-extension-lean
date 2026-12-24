-- Modified copy of PaperLib/Analysis/SeveralComplexVariablesDbar/CompactSupport.lean from
-- https://github.com/google-deepmind/formal-papers at commit 147a587fa6107c25dde3dc9ec88d9af9872530c8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Complex.Pompeiu.Basic

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Pompeiu.Parameter

/-!
# Compactly Supported Cauchy--Riemann Equations and Hartogs--Bochner Extension

In complex dimension one, a compactly supported source `f : ℂ → ℂ` admits a compactly supported
`C¹` primitive for the inhomogeneous Cauchy--Riemann equation `∂u / ∂(conj z) = f` only when all of
its holomorphic moments vanish. In complex dimension `2 ≤ Fintype.card ι`, Ehrenpreis observed that
the overdetermined coordinate compatibility system `∂f_j / ∂(conj z_i) = ∂f_i / ∂(conj z_j)`
automatically eliminates every moment obstruction: the slice Cauchy primitive
`Complex.sliceCauchyPrimitive i₀ (f i₀)` along any coordinate `i₀ : ι` is globally as smooth as `f`,
has compact support, solves `∂u / ∂(conj z_j) = f_j` for every `j : ι`, is independent of `i₀`, and
vanishes on every unbounded connected open component of `(⋃ j, tsupport (f j))ᶜ`. Combining
Ehrenpreis's theorem with a smooth cutoff around `frontier Ω` yields the Hartogs--Bochner boundary
extension theorem for bounded domains `Ω ⊆ ι → ℂ` with connected exterior `(closure Ω)ᶜ`.

## Main declarations

* `Complex.IsDelBarClosedOn`: coordinate `∂̄`-closedness of an indexed `(0, 1)`-family
  `f : ι → (ι → ℂ) → F` on a subset `U ⊆ ι → ℂ`, together with algebraic closure rules, automatic
  satisfaction on subsingleton index types (`Complex.isDelBarClosedOn_of_subsingleton`), exactness
  of `C²` coordinate conjugate Wirtinger gradients (`Complex.isDelBarClosedOn_conjWirtingerDeriv`),
  and `[Nontrivial F]` positive and negative witnesses on `Fin 2 → ℂ`
  (`Complex.exists_isDelBarClosedOn_fin_two`, `Complex.exists_not_isDelBarClosedOn_fin_two`).
* `Complex.sliceCauchyPrimitive`: the slice Cauchy primitive
  `z ↦ TauCeti.cauchyTransform (fun ζ ↦ g (Function.update z i₀ ζ)) (z i₀)` along coordinate `i₀`,
  with linearity, support-vanishing, and `ContDiff ℝ k` regularity APIs.
* `Complex.integral_conjWirtingerDeriv_apply_eq_zero_of_hasCompactSupport`,
  `Complex.integral_smul_conjWirtingerDeriv_eq_zero_of_hasCompactSupport`,
  `Complex.integral_monomial_smul_conjWirtingerDeriv_eq_zero_of_hasCompactSupport`:
  vanishing of Haar integrals of directional conjugate Wirtinger derivatives of compactly supported
  `C¹` maps and orthogonality against functions complex differentiable near `tsupport u` (in
  particular all monomials `∏ k, z k ^ α k`) with respect to any additive Haar measure.
* `Complex.not_exists_hasCompactSupport_conjWirtingerDeriv_eq_of_integral_ne_zero`,
  `Complex.exists_isDelBarClosedOn_fin_one_not_exists_hasCompactSupport_primitive`:
  the dimension-one moment obstruction on `ℂ` and an explicit smooth compactly supported
  `∂̄`-closed family on `Fin 1 → ℂ` admitting no compactly supported `C¹` `∂̄`-primitive.
* `Complex.differentiableAt_of_conjWirtingerDeriv_single_eq_zero`:
  coordinate-wise Cauchy--Riemann holomorphicity criterion on `ι → ℂ`.
* `Complex.contDiff_sliceCauchyPrimitive`,
  `Complex.conjWirtingerDeriv_sliceCauchyPrimitive_eq`,
  `Complex.hasCompactSupport_sliceCauchyPrimitive_of_card_ge_two`,
  `Complex.sliceCauchyPrimitive_eq_sliceCauchyPrimitive`,
  `Complex.sliceCauchyPrimitive_eq_zero_on_unbounded_connected`,
  `Complex.tsupport_sliceCauchyPrimitive_subset_of_isConnected_compl`,
  `Complex.existsUnique_hasCompactSupport_conjWirtingerDeriv_eq`:
  Ehrenpreis's compactly supported `∂̄`-theorem in complex dimension `2 ≤ Fintype.card ι`.
* `Complex.frontier_subset_closure_compl_closure_of_interior_closure_subset`,
  `Complex.hartogs_bochner_extension`,
  `Complex.hartogs_bochner_extension_eqOn_of_isConnected`,
  `Complex.hartogs_bochner_extension_unique_on_domain`:
  the Hartogs--Bochner boundary extension theorem (`2 ≤ Fintype.card ι`) and analytic uniqueness on
  connected domains.

## References

* Duong Thi Thuy Van, Kieu Phuong Chi, *Oka-Weil approximation theorem for polynomials with
  exponents in compact convex sets in $\mathbb R^n$*, arXiv:2610.21181 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Bornology ComplexConjugate Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace Complex

/-! ### Coordinate `∂̄`-closed `(0, 1)`-families and slice Cauchy primitives -/

section IsDelBarClosedOn

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A coordinate `(0, 1)`-family `f : ι → (ι → ℂ) → F` is **`∂̄`-closed on `U ⊆ ι → ℂ`** if
`∂(f j)/∂(conj z_i) = ∂(f i)/∂(conj z_j)` at every point `z ∈ U` and for all `i, j : ι`. -/
def IsDelBarClosedOn (f : ι → (ι → ℂ) → F) (U : Set (ι → ℂ)) : Prop :=
  ∀ z ∈ U, ∀ i j : ι,
    TauCeti.conjWirtingerDeriv (f j) z (Pi.single i 1) =
      TauCeti.conjWirtingerDeriv (f i) z (Pi.single j 1)

/-- Characterization of `Complex.IsDelBarClosedOn` via coordinate `∂̄`-symmetry. -/
@[simp, grind =]
theorem isDelBarClosedOn_iff {f : ι → (ι → ℂ) → F} {U : Set (ι → ℂ)} :
    IsDelBarClosedOn f U ↔
      ∀ z ∈ U, ∀ i j : ι,
        TauCeti.conjWirtingerDeriv (f j) z (Pi.single i 1) =
          TauCeti.conjWirtingerDeriv (f i) z (Pi.single j 1) :=
  Iff.rfl

end IsDelBarClosedOn

section Witnesses

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

end Witnesses

section SliceCauchyPrimitive

variable {ι F : Type*} [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℂ F]

end SliceCauchyPrimitive

/-! ### Holomorphic orthogonality of `∂̄` and the dimension-one moment obstruction -/

section IntegrationByPartsAndDimOne

/-- The Haar integral of a directional conjugate Wirtinger derivative `∂w/∂(conj v)` of a
compactly supported `C¹` map `w : E → F` vanishes on any finite-dimensional complex normed space
`E`. -/
theorem integral_conjWirtingerDeriv_apply_eq_zero_of_hasCompactSupport
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {w : E → F} (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) (v : E) :
    ∫ z, TauCeti.conjWirtingerDeriv w z v ∂μ = 0 := by
  simp_rw [TauCeti.conjWirtingerDeriv_apply]
  have hi1 : Integrable (fun z ↦ fderiv ℝ w z v) μ :=
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport hw hwc v
  have hi2 : Integrable (fun z ↦ I • fderiv ℝ w z (I • v)) μ :=
    (TauCeti.integrable_fderiv_apply_of_hasCompactSupport hw hwc (I • v)).smul I
  rw [integral_smul, integral_add hi1 hi2, integral_smul,
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hw hwc,
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hw hwc]
  simp

end IntegrationByPartsAndDimOne

/-! ### Ehrenpreis's compactly supported `∂̄`-theorem (`2 ≤ Fintype.card ι`) -/

section EhrenpreisCompactSupport

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Coordinate Cauchy--Riemann criterion**: a real-differentiable map `g : (ι → ℂ) → F` whose
coordinate conjugate Wirtinger derivatives `∂g/∂(conj z_j)` all vanish at `z` is complex
differentiable at `z`. -/
theorem differentiableAt_of_conjWirtingerDeriv_single_eq_zero
    {g : (ι → ℂ) → F} {z : ι → ℂ} (hg : DifferentiableAt ℝ g z)
    (h0 : ∀ j : ι, TauCeti.conjWirtingerDeriv g z (Pi.single j 1) = 0) :
    DifferentiableAt ℂ g z := by
  rw [TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero hg]
  ext v
  have hv : v = ∑ j : ι, v j • Pi.single j (1 : ℂ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [ContinuousLinearMap.map_smulₛₗ, h0 j, smul_zero]

section CompleteSpace

variable [CompleteSpace F]

end CompleteSpace

end EhrenpreisCompactSupport

/-! ### Hartogs--Bochner boundary extension theorem (`2 ≤ Fintype.card ι`) -/

section HartogsBochner

section Existence

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace F]

end Existence

section Uniqueness

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

end Uniqueness

end HartogsBochner

end Complex
