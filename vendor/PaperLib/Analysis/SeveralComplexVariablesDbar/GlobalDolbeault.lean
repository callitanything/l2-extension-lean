-- Modified copy of PaperLib/Analysis/SeveralComplexVariablesDbar/GlobalDolbeault.lean from
-- https://github.com/google-deepmind/formal-papers at commit 147a587fa6107c25dde3dc9ec88d9af9872530c8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Complex.Wirtinger.Forms
public import TauCeti.Analysis.Complex.Wirtinger.Polydisc

import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.PowerSeries.Polydisc
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Coordinate Bidegree Calculus, Global Dolbeault Exactness on Polydiscs, and Cousin's First Problem

This module develops the coordinate bidegree $\bar{\partial}$-operator `Complex.delBarBiCoeff` and
additive Cousin $1$-cocycles `Complex.IsAdditiveCousinCocycle`, proves the coordinate Leibniz rule
and multivariate Taylor--Runge entire approximation on concentric polydiscs, establishes global
Dolbeault--Grothendieck exactness on extended open polydiscs `∏_i eball (c i) (R i)` and `ι → ℂ`,
and solves Cousin's first problem via smooth $(0, 1)$ $\bar{\partial}$-exactness.

## Main declarations

* `Complex.delBarBiCoeff`, `Complex.delBarBiCoeff_delBarBiCoeff`, `Complex.delBarCoeff_fun_smul`:
  coordinate bidegree $\bar{\partial}$-operator, $\bar{\partial}_{\mathrm{bi}}^2 = 0$, and scalar
  Leibniz rule.
* `Complex.IsAdditiveCousinCocycle`, `Complex.isAdditiveCousinCocycle_of_principalParts`,
  `Complex.exists_isAdditiveCousinCocycle_fin_two`,
  `Complex.exists_not_isAdditiveCousinCocycle_fin_two`: additive Cousin $1$-cocycles and
  non-vacuity witnesses on `Fin 2 → ℂ`.
* `Complex.exists_differentiable_norm_sub_lt_on_closedPolydisc`: multivariate Taylor--Runge entire
  approximation on concentric polydiscs.
* `Complex.exists_contDiffOn_conjWirtingerDeriv_eq_of_eball_pi`,
  `Complex.exists_contDiff_conjWirtingerDeriv_apply_single_eq`,
  `Complex.exists_contDiffOn_delBarCoeff_eq_of_eball_pi`,
  `Complex.exists_contDiff_delBarCoeff_eq`, `Complex.exists_contDiff_delBarBiCoeff_eq`: global
  Dolbeault--Grothendieck exactness on extended open polydiscs and on $\mathbb{C}^\iota$.
* `Complex.IsAdditiveCousinCocycle.exists_differentiableOn_sub_eq_of_dbar_exact`,
  `Complex.IsAdditiveCousinCocycle.exists_differentiableOn_sub_eq_of_eball_pi`,
  `Complex.IsAdditiveCousinCocycle.exists_differentiableOn_sub_eq_univ`,
  `Complex.exists_differentiableOn_sub_principalPart_of_eball_pi`: holomorphic splitting of
  additive Cousin $1$-cocycles and global principal-part gluing.

## References

* Duong Thi Thuy Van, Kieu Phuong Chi, *Oka-Weil approximation theorem for polynomials with
  exponents in compact convex sets in $\mathbb R^n$*, arXiv:2610.21181 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace Complex

/-! ### Coordinate `(p, q)`-Differential and Additive Cousin Cocycles -/

section BidegreeDelBar
variable {ι : Type*} [LinearOrder ι] [Fintype ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

end BidegreeDelBar

section AdditiveCousin
variable {ι A : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- An *additive Cousin `1`-cocycle* (holomorphic Čech `1`-cocycle) on a family of subsets
`U : A → Set (ι → ℂ)` valued in a complex normed space `F` is a family
`g : A → A → (ι → ℂ) → F` such that each `g α β` is complex differentiable on `U α ∩ U β` and
`g α β z + g β γ z = g α γ z` holds on every triple overlap `U α ∩ U β ∩ U γ`. -/
def IsAdditiveCousinCocycle (U : A → Set (ι → ℂ)) (g : A → A → (ι → ℂ) → F) : Prop :=
  (∀ α β, DifferentiableOn ℂ (g α β) (U α ∩ U β)) ∧
    ∀ α β γ, ∀ z ∈ U α ∩ U β ∩ U γ, g α β z + g β γ z = g α γ z

/-- Pairwise overlap complex differentiability of an additive Cousin `1`-cocycle. -/
theorem IsAdditiveCousinCocycle.differentiableOn {U : A → Set (ι → ℂ)} {g : A → A → (ι → ℂ) → F}
    (hg : IsAdditiveCousinCocycle U g) (α β : A) : DifferentiableOn ℂ (g α β) (U α ∩ U β) :=
  hg.1 α β

/-- Triple-overlap cocycle identity of an additive Cousin `1`-cocycle. -/
theorem IsAdditiveCousinCocycle.cocycle {U : A → Set (ι → ℂ)} {g : A → A → (ι → ℂ) → F}
    (hg : IsAdditiveCousinCocycle U g) {α β γ : A} {z : ι → ℂ} (hz : z ∈ U α ∩ U β ∩ U γ) :
    g α β z + g β γ z = g α γ z := hg.2 α β γ z hz

end AdditiveCousin

/-! ### Multivariate Taylor--Runge Entire Approximation on Concentric Polydiscs -/

section TaylorRunge
variable {ι : Type*} [Finite ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace F]

end TaylorRunge

/-! ### Global Dolbeault--Grothendieck Exactness on Extended Open Polydiscs and `ι → ℂ` -/

section GlobalDolbeault

private lemma differentiableAt_of_conjWirtingerDeriv_single_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {g : (ι → ℂ) → F} {z : ι → ℂ} (hg : DifferentiableAt ℝ g z)
    (h0 : ∀ j, TauCeti.conjWirtingerDeriv g z (Pi.single j 1) = 0) :
    DifferentiableAt ℂ g z := by
  refine (TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero hg).2 ?_
  ext v
  have hv : v = ∑ j : ι, v j • Pi.single j (1 : ℂ) := by
    ext i; simp [Pi.single_apply]
  rw [hv, map_sum]
  simp [map_smulₛₗ, h0]

section OneForms
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

end OneForms

section HigherForms
variable {ι : Type*} [LinearOrder ι] [Fintype ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

end HigherForms

end GlobalDolbeault

/-! ### Solution of Cousin's First (Additive) Problem via `(0, 1)` `\bar{\partial}`-Exactness -/

section CousinFirstProblem
variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Solution of Cousin's first (additive) problem via `(0, 1)` `\bar{\partial}`-exactness.**
On any open set `Ω ⊆ ι → ℂ` where smooth `\bar{\partial}`-closed `F`-valued `(0, 1)`-families admit
smooth `\bar{\partial}`-primitives, every additive Cousin `1`-cocycle `g` on an open cover `U` of
`Ω` splits holomorphically as `h β z - h α z = g α β z` on `U α ∩ U β`. -/
theorem IsAdditiveCousinCocycle.exists_differentiableOn_sub_eq_of_dbar_exact
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    (hdbar : ∀ f : ι → (ι → ℂ) → F, (∀ j, ContDiffOn ℝ ∞ (f j) Ω) →
      (∀ z ∈ Ω, ∀ i j,
        TauCeti.conjWirtingerDeriv (f j) z (Pi.single i 1) =
          TauCeti.conjWirtingerDeriv (f i) z (Pi.single j 1)) →
      ∃ u : (ι → ℂ) → F, ContDiffOn ℝ ∞ u Ω ∧
        ∀ z ∈ Ω, ∀ j, TauCeti.conjWirtingerDeriv u z (Pi.single j 1) = f j z)
    {U : A → Set (ι → ℂ)} (hU_open : ∀ α, IsOpen (U α)) (hU_sub : ∀ α, U α ⊆ Ω)
    (hcover : Ω ⊆ ⋃ α, U α) {g : A → A → (ι → ℂ) → F}
    (hg : IsAdditiveCousinCocycle U g) :
    ∃ h : A → (ι → ℂ) → F, (∀ α, DifferentiableOn ℂ (h α) (U α)) ∧
      ∀ α β, ∀ z ∈ U α ∩ U β, h β z - h α z = g α β z := by
  classical
  let Ωo : Opens (ι → ℂ) := ⟨Ω, hΩ⟩
  have : LocallyCompactSpace Ωo := hΩ.locallyCompactSpace
  let V : A → Set Ωo := fun γ ↦ Subtype.val ⁻¹' U γ
  have hVo (γ : A) : IsOpen (V γ) := (hU_open γ).preimage continuous_subtypeVal
  have hVcov : (univ : Set Ωo) ⊆ ⋃ γ, V γ := fun x _ ↦
    let ⟨γ, hxγ⟩ := mem_iUnion.1 (hcover x.property); mem_iUnion.2 ⟨γ, hxγ⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ι → ℂ)
    (M := Ωo) isClosed_univ V hVo hVcov
  let ρe : A → (ι → ℂ) → ℝ := fun γ ↦ Subtype.val.extend (fun x : Ωo ↦ ρ γ x) 0
  have hρe_smooth (γ : A) {z : ι → ℂ} (hz : z ∈ Ω) : ContDiffAt ℝ ∞ (ρe γ) z :=
    ((ContMDiffMap.contMDiffOn_extend Ωo (ρ γ) 0).contDiffOn).contDiffAt (hΩ.mem_nhds hz)
  have hρe_apply (γ : A) {z : ι → ℂ} (hz : z ∈ Ω) : ρe γ z = ρ γ ⟨z, hz⟩ :=
    Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩
  let s : A → (ι → ℂ) → F := fun α z ↦ ∑ᶠ γ, ρe γ z • g γ α z
  have hs_fin (β : A) {z : ι → ℂ} (hzΩ : z ∈ Ω) :
      s β z = ∑ γ ∈ ρ.finsupport ⟨z, hzΩ⟩, ρ γ ⟨z, hzΩ⟩ • g γ β z := by
    change (∑ᶠ γ, ρe γ z • g γ β z) = _
    rw [finsum_eq_sum_of_support_subset _ fun γ hγ ↦ by
      rw [Finset.mem_coe, ρ.mem_finsupport ⟨z, hzΩ⟩, Function.mem_support]
      exact (hρe_apply γ hzΩ) ▸ left_ne_zero_of_smul hγ]
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [hρe_apply γ hzΩ]
  have hs_smooth (α : A) {z₀ : ι → ℂ} (hz₀ : z₀ ∈ U α) : ContDiffAt ℝ ∞ (s α) z₀ := by
    let x₀ : Ωo := ⟨z₀, hU_sub α hz₀⟩
    have heq : s α =ᶠ[𝓝 z₀] fun z ↦ ∑ γ ∈ ρ.fintsupport x₀, ρe γ z • g γ α z := by
      filter_upwards [hΩ.isOpenMap_subtypeVal.image_mem_nhds
        (ρ.eventually_finsupport_subset x₀)] with z hz
      rcases hz with ⟨x, hx, rfl⟩
      refine finsum_eq_sum_of_support_subset _ fun γ hγ ↦ hx ?_
      rw [ρ.mem_finsupport x, Function.mem_support]
      exact (hρe_apply γ x.property) ▸ left_ne_zero_of_smul hγ
    refine (ContDiffAt.sum fun γ hγ ↦ (hρe_smooth γ (hU_sub α hz₀)).smul ?_).congr_of_eventuallyEq
      heq
    have hopen : IsOpen (U γ ∩ U α) := (hU_open γ).inter (hU_open α)
    exact (((hg.differentiableOn γ α).contDiffOn_of_finiteDimensional (n := ∞) hopen).contDiffAt
      (hopen.mem_nhds ⟨hρ γ ((ρ.mem_fintsupport_iff x₀ γ).1 hγ), hz₀⟩)).restrict_scalars ℝ
  have hs_diff {α β : A} {z : ι → ℂ} (hz : z ∈ U α ∩ U β) : s β z - s α z = g α β z := by
    have hzΩ : z ∈ Ω := hU_sub α hz.1
    let x : Ωo := ⟨z, hzΩ⟩
    rw [hs_fin β hzΩ, hs_fin α hzΩ, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun γ hγ ↦ by
      have hzγ := hρ γ (subset_tsupport _ ((ρ.mem_finsupport x).1 hγ))
      rw [← smul_sub, sub_eq_of_eq_add' (hg.cocycle ⟨⟨hzγ, hz.1⟩, hz.2⟩).symm],
      ← Finset.sum_smul, ρ.sum_finsupport x (mem_univ x), one_smul]
  let idx (z : ι → ℂ) (hz : z ∈ Ω) : A := Classical.choose (mem_iUnion.1 (hcover hz))
  let f : ι → (ι → ℂ) → F := fun j z ↦
    if hz : z ∈ Ω then TauCeti.conjWirtingerDeriv (s (idx z hz)) z (Pi.single j 1) else 0
  have hf_eq {α : A} {z : ι → ℂ} (hz : z ∈ U α) (j : ι) :
      f j z = TauCeti.conjWirtingerDeriv (s α) z (Pi.single j 1) := by
    have hzΩ : z ∈ Ω := hU_sub α hz
    simp only [f, hzΩ, dite_true]
    set β := idx z hzΩ
    have hzβ : z ∈ U β := Classical.choose_spec (mem_iUnion.1 (hcover hzΩ))
    have hnhds := ((hU_open α).inter (hU_open β)).mem_nhds ⟨hz, hzβ⟩
    have heq : (fun w ↦ s β w - s α w) =ᶠ[𝓝 z] g α β :=
      eventually_of_mem hnhds fun _ hw ↦ hs_diff hw
    have hzero : TauCeti.conjWirtingerDeriv (s β - s α) z (Pi.single j 1) = 0 := by
      change TauCeti.conjWirtingerDeriv (fun w ↦ s β w - s α w) z (Pi.single j 1) = 0
      rw [heq.conjWirtingerDeriv_eq,
        ((hg.differentiableOn α β).differentiableAt hnhds).conjWirtingerDeriv_eq_zero, zero_apply]
    rwa [TauCeti.conjWirtingerDeriv_sub ((hs_smooth β hzβ).differentiableAt (by simp))
      ((hs_smooth α hz).differentiableAt (by simp)), sub_apply, sub_eq_zero] at hzero
  have hf_smooth (j : ι) : ContDiffOn ℝ ∞ (f j) Ω :=
    contDiffOn_of_locally_contDiffOn fun z hz ↦ by
      obtain ⟨α, hzα⟩ := mem_iUnion.1 (hcover hz)
      have hon : ContDiffOn ℝ ∞
          (fun w ↦ TauCeti.conjWirtingerDeriv (s α) w (Pi.single j 1)) (U α) :=
        fun _ hw ↦ ((hs_smooth α hw).conjWirtingerDeriv_apply (m := ∞) (by simp) _).contDiffWithinAt
      exact ⟨U α, hU_open α, hzα, (hon.congr fun _ hw ↦ hf_eq hw j).mono inter_subset_right⟩
  have hf_closed : ∀ z ∈ Ω, ∀ i j,
      TauCeti.conjWirtingerDeriv (f j) z (Pi.single i 1) =
        TauCeti.conjWirtingerDeriv (f i) z (Pi.single j 1) := fun z hz i j ↦ by
    obtain ⟨α, hzα⟩ := mem_iUnion.1 (hcover hz)
    have hev (k : ι) : f k =ᶠ[𝓝 z] fun w ↦ TauCeti.conjWirtingerDeriv (s α) w (Pi.single k 1) :=
      eventually_of_mem ((hU_open α).mem_nhds hzα) fun _ hw ↦ hf_eq hw k
    rw [(hev j).conjWirtingerDeriv_eq, (hev i).conjWirtingerDeriv_eq]
    exact TauCeti.conjWirtingerDeriv_conjWirtingerDeriv_comm
      ((hs_smooth α hzα).of_le (by simp)) (Pi.single j 1) (Pi.single i 1)
  obtain ⟨u, hu_smooth, hu_eq⟩ := hdbar f hf_smooth hf_closed
  refine ⟨fun α ↦ s α - u, fun α z hz ↦ ?_, fun α β z hz ↦ ?_⟩
  · have hs_d := (hs_smooth α hz).differentiableAt (by simp)
    have hu_d := (hu_smooth.contDiffAt (hΩ.mem_nhds (hU_sub α hz))).differentiableAt (by simp)
    refine (differentiableAt_of_conjWirtingerDeriv_single_eq_zero (hs_d.sub hu_d)
      fun j ↦ ?_).differentiableWithinAt
    rw [TauCeti.conjWirtingerDeriv_sub hs_d hu_d, sub_apply, ← hf_eq hz j,
      hu_eq z (hU_sub α hz) j, sub_self]
  · simp only [Pi.sub_apply]; rw [sub_sub_sub_cancel_right, hs_diff hz]

end CousinFirstProblem

section CousinPolydisc
variable {ι A : Type*} [Finite ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace F]

end CousinPolydisc

end Complex
