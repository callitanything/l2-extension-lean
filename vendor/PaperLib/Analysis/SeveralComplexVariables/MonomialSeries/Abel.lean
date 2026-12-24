-- Modified copy of PaperLib/Analysis/SeveralComplexVariables/MonomialSeries/Abel.lean from
-- https://github.com/google-deepmind/formal-papers at commit 147a587fa6107c25dde3dc9ec88d9af9872530c8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.PowerSeries.Polydisc
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Abel's Lemma and Logarithmic Convexity of Monomial Convergence Domains

This module establishes Abel's lemma and Bochner's logarithmic convexity theorem for multivariate
Banach-valued monomial series $\sum_{\alpha \in \mathbb{N}^\iota} z^\alpha c_\alpha$: geometric
majorant summability, uniform convergence on compact sub-polydiscs, analyticity and complex
differentiability on open polydiscs and on the open domain of absolute convergence
`Complex.monomialConvDomain`, equality with the interior of the bounded-term locus
`Complex.monomialBoundedSet`, complete Reinhardt and logarithmic convexity properties, and
nontrivial membership separation witnesses.

## Main declarations

* `Complex.summable_prod_pow_mul_norm_of_norm_smul_le`,
  `Complex.tsum_prod_pow_mul_norm_le_of_norm_smul_le`,
  `Complex.summable_norm_monomial_of_norm_smul_le`,
  `Complex.tendstoUniformlyOn_monomial_of_norm_smul_le`,
  `Complex.analyticOnNhd_monomial_tsum_of_norm_smul_le`,
  `Complex.differentiableOn_monomial_tsum_of_norm_smul_le`: Abel's lemma for monomial series.
* `Complex.monomialBoundedSet`, `Complex.monomialConvDomain`,
  `Complex.monomialConvDomain_eq_interior_monomialBoundedSet`,
  `Complex.isCompleteReinhardt_monomialBoundedSet`, `Complex.isLogConvex_monomialBoundedSet`,
  `Complex.isCompleteReinhardt_monomialConvDomain`, `Complex.isLogConvex_monomialConvDomain`,
  `Complex.analyticOnNhd_tsum_monomialConvDomain`,
  `Complex.differentiableOn_tsum_monomialConvDomain`,
  `Complex.exists_mem_and_notMem_monomialBoundedSet`,
  `Complex.exists_mem_and_notMem_monomialConvDomain`: Bochner's logarithmic convexity theorem and
  nontrivial membership separation witnesses.

## References

* Xue Zhang, *Periodic multivariate formal power series*, arXiv:2206.05525 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Abel's Lemma and Logarithmic Convexity of Monomial Convergence Domains -/

section AbelNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*} [Fintype ι]

private lemma prod_pow_mul_norm_le_geometric {c : (ι → ℕ) → E} {w : ι → ℂ} {M : ℝ}
    (hc : ∀ α : ι → ℕ, ‖(∏ i, w i ^ α i) • c α‖ ≤ M) {r : ι → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hrw : ∀ i, r i < ‖w i‖) (α : ι → ℕ) :
    (∏ i, r i ^ α i) * ‖c α‖ ≤ M * ∏ i, (r i / ‖w i‖) ^ α i := by
  have hw₀ (i : ι) : 0 < ‖w i‖ := (hr₀ i).trans_lt (hrw i)
  have hreq (i : ι) : r i = (r i / ‖w i‖) * ‖w i‖ := (div_mul_cancel₀ (r i) (hw₀ i).ne').symm
  have hq₀ (i : ι) : 0 ≤ r i / ‖w i‖ := div_nonneg (hr₀ i) (hw₀ i).le
  calc
    (∏ i, r i ^ α i) * ‖c α‖
        = (∏ i, (r i / ‖w i‖) ^ α i) * ((∏ i, ‖w i‖ ^ α i) * ‖c α‖) := by
          conv_lhs => enter [1, 2, i]; rw [hreq i, mul_pow]
          rw [Finset.prod_mul_distrib, mul_assoc]
    _ = (∏ i, (r i / ‖w i‖) ^ α i) * ‖(∏ i, w i ^ α i) • c α‖ := by
          simp only [norm_smul, norm_prod, norm_pow]
    _ ≤ (∏ i, (r i / ‖w i‖) ^ α i) * M :=
          mul_le_mul_of_nonneg_left (hc α) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hq₀ i) _)
    _ = M * ∏ i, (r i / ‖w i‖) ^ α i := mul_comm _ _

private lemma hasSum_prod_ratio_geometric {w : ι → ℂ} {r : ι → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hrw : ∀ i, r i < ‖w i‖) :
    HasSum (fun α : ι → ℕ ↦ ∏ i, (r i / ‖w i‖) ^ α i) (∏ i, (1 - r i / ‖w i‖)⁻¹) := by
  refine TauCeti.hasSum_prod_geometric_of_norm_lt_one fun i ↦ ?_
  have hw₀ : 0 < ‖w i‖ := (hr₀ i).trans_lt (hrw i)
  rw [Real.norm_of_nonneg (div_nonneg (hr₀ i) hw₀.le), div_lt_one hw₀]
  exact hrw i

/-- **Abel's lemma (numerical majorant summability).** If `‖w^α • c α‖ ≤ M` for all `α : ι → ℕ`
and `0 ≤ r i < ‖w i‖` for all `i : ι`, then `∑_α r^α ‖c α‖` is summable. -/
theorem summable_prod_pow_mul_norm_of_norm_smul_le {c : (ι → ℕ) → E} {w : ι → ℂ} {M : ℝ}
    (hc : ∀ α : ι → ℕ, ‖(∏ i, w i ^ α i) • c α‖ ≤ M) {r : ι → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hrw : ∀ i, r i < ‖w i‖) :
    Summable (fun α : ι → ℕ ↦ (∏ i, r i ^ α i) * ‖c α‖) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr₀ i) _) (norm_nonneg _))
    (prod_pow_mul_norm_le_geometric hc hr₀ hrw)
    ((hasSum_prod_ratio_geometric hr₀ hrw).summable.mul_left M)

/-- **Abel's lemma (pointwise absolute summability).** If `‖w^α • c α‖ ≤ M` for all `α : ι → ℕ`
and `‖z i‖ < ‖w i‖` for all `i : ι`, then `∑_α ‖z^α • c α‖` is summable. -/
theorem summable_norm_monomial_of_norm_smul_le {c : (ι → ℕ) → E} {w : ι → ℂ} {M : ℝ}
    (hc : ∀ α : ι → ℕ, ‖(∏ i, w i ^ α i) • c α‖ ≤ M) {z : ι → ℂ}
    (hzw : ∀ i, ‖z i‖ < ‖w i‖) :
    Summable (fun α : ι → ℕ ↦ ‖(∏ i, z i ^ α i) • c α‖) := by
  have heq : (fun α : ι → ℕ ↦ ‖(∏ i, z i ^ α i) • c α‖) =
      fun α : ι → ℕ ↦ (∏ i, ‖z i‖ ^ α i) * ‖c α‖ := by ext α; simp [norm_smul, norm_prod]
  rw [heq]
  exact summable_prod_pow_mul_norm_of_norm_smul_le hc (fun i ↦ norm_nonneg (z i)) hzw

end AbelNormed

section AbelBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {ι : Type*} [Fintype ι]

/-- **Abel's lemma (uniform convergence on compact sub-polydiscs).** If `‖w^α • c α‖ ≤ M` for all
`α : ι → ℕ` and `0 ≤ r i < ‖w i‖` for all `i : ι`, then the finite partial sums of
`∑_α z^α • c α` converge uniformly on `∏_i closedBall 0 (r i)`. -/
theorem tendstoUniformlyOn_monomial_of_norm_smul_le {c : (ι → ℕ) → E} {w : ι → ℂ} {M : ℝ}
    (hc : ∀ α : ι → ℕ, ‖(∏ i, w i ^ α i) • c α‖ ≤ M) {r : ι → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hrw : ∀ i, r i < ‖w i‖) :
    TendstoUniformlyOn
      (fun A : Finset (ι → ℕ) ↦ fun z : ι → ℂ ↦ ∑ α ∈ A, (∏ i, z i ^ α i) • c α)
      (fun z : ι → ℂ ↦ ∑' α : ι → ℕ, (∏ i, z i ^ α i) • c α) atTop
      (univ.pi fun i ↦ closedBall 0 (r i)) := by
  refine tendstoUniformlyOn_tsum (summable_prod_pow_mul_norm_of_norm_smul_le hc hr₀ hrw)
    fun α z hz ↦ ?_
  rw [norm_smul, norm_prod]
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_)
    (norm_nonneg _)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by simpa only [mem_closedBall, dist_zero_right] using hz i trivial) _

private lemma differentiable_finset_prod_complex {κ : Type*} (s : Finset κ) {f : κ → ℂ → ℂ}
    (hf : ∀ j ∈ s, Differentiable ℂ (f j)) :
    Differentiable ℂ (fun x : ℂ ↦ ∏ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.prod_empty] using differentiable_const 1
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

omit [CompleteSpace E] in
private lemma differentiable_monomial_slice [DecidableEq ι] (c : (ι → ℕ) → E)
    (α : ι → ℕ) (y : ι → ℂ) (i : ι) :
    Differentiable ℂ (fun x : ℂ ↦ (∏ j, Function.update y i x j ^ α j) • c α) := by
  refine (differentiable_finset_prod_complex Finset.univ fun j _ ↦ ?_).smul
    (differentiable_const (c α))
  by_cases hji : j = i
  · subst hji
    simpa only [Function.update_self] using
      (differentiable_pow (α j) : Differentiable ℂ fun x : ℂ ↦ x ^ α j)
  · simpa only [Function.update_of_ne hji] using differentiable_const (y j ^ α j)

/-- **Abel's lemma (analyticity on the open polydisc).** If `‖w^α • c α‖ ≤ M` for all `α : ι → ℕ`,
then the monomial series sum `z ↦ ∑' α, z^α • c α` is complex-analytic on `∏_i B(0, ‖w i‖)`. -/
theorem analyticOnNhd_monomial_tsum_of_norm_smul_le {c : (ι → ℕ) → E} {w : ι → ℂ} {M : ℝ}
    (hc : ∀ α : ι → ℕ, ‖(∏ i, w i ^ α i) • c α‖ ≤ M) :
    AnalyticOnNhd ℂ (fun z : ι → ℂ ↦ ∑' α : ι → ℕ, (∏ i, z i ^ α i) • c α)
      (univ.pi fun i ↦ ball 0 ‖w i‖) := by
  classical
  intro z hz
  have hzw (i : ι) : ‖z i‖ < ‖w i‖ := mem_ball_zero_iff.mp (hz i trivial)
  let r : ι → ℝ := fun i ↦ (‖z i‖ + ‖w i‖) / 2
  have hr₀ (i : ι) : 0 ≤ r i := by dsimp [r]; positivity
  have hzr (i : ι) : ‖z i‖ < r i := by dsimp [r]; linarith [hzw i]
  have hrw (i : ι) : r i < ‖w i‖ := by dsimp [r]; linarith [hzw i]
  have hmaj : Summable (fun α : ι → ℕ ↦ (∏ i, r i ^ α i) * ‖c α‖) :=
    summable_prod_pow_mul_norm_of_norm_smul_le hc hr₀ hrw
  have hbound (α : ι → ℕ) (y : ι → ℂ) (hy : y ∈ univ.pi fun i ↦ closedBall (0 : ℂ) (r i)) :
      ‖(∏ i, y i ^ α i) • c α‖ ≤ (∏ i, r i ^ α i) * ‖c α‖ := by
    rw [norm_smul, norm_prod]
    refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_)
      (norm_nonneg _)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [mem_closedBall, dist_zero_right] using hy i trivial) _
  set V := univ.pi fun i ↦ ball (0 : ℂ) (r i)
  have hV_open : IsOpen V := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball
  have hzV : z ∈ V := fun i _ ↦ mem_ball_zero_iff.mpr (hzr i)
  have hcont : ContinuousOn (fun y : ι → ℂ ↦ ∑' α : ι → ℕ, (∏ i, y i ^ α i) • c α) V :=
    ((tendstoUniformlyOn_monomial_of_norm_smul_le hc hr₀ hrw).mono
      (pi_mono fun _ _ ↦ ball_subset_closedBall)).continuousOn
      (Frequently.of_forall fun _ ↦ Continuous.continuousOn (by fun_prop))
  refine hcont.analyticAt_of_differentiableAt_update (hV_open.mem_nhds hzV) fun y hy i ↦ ?_
  have hslice : DifferentiableOn ℂ
      (fun x : ℂ ↦ ∑' α : ι → ℕ, (∏ j, Function.update y i x j ^ α j) • c α)
      (ball (0 : ℂ) (r i)) := by
    refine differentiableOn_tsum_of_summable_norm hmaj
      (fun α ↦ (differentiable_monomial_slice c α y i).differentiableOn) isOpen_ball
      (fun α x hx ↦ hbound α (Function.update y i x) fun j _ ↦ ?_)
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using ball_subset_closedBall hx
    · simpa only [Function.update_of_ne hji] using ball_subset_closedBall (hy j trivial)
  exact hslice.differentiableAt (isOpen_ball.mem_nhds (hy i trivial))

end AbelBanach

end Complex
