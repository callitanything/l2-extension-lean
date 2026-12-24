-- Modified copy of PaperLib/Analysis/SeveralComplexVariables/Plurisubharmonic/MaximumPrinciple.lean from
-- https://github.com/google-deepmind/formal-papers at commit 147a587fa6107c25dde3dc9ec88d9af9872530c8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Subpath

/-!
# Plurisubharmonicity of Holomorphic Moduli and Maximum Principles

Proves plurisubharmonicity of `log ‖f‖` and `‖f‖ ^ p` (`0 < p`) for holomorphic `f : V → ℂ` on
open sets via Jensen's formula, establishes the strong and compact boundary maximum principles for
plurisubharmonic functions, and provides `[Nontrivial V]` positive and negative witnesses.

## Main declarations

* `Complex.continuousOn_log_ofReal_norm`, `Complex.isPlurisubharmonicOn_log_ofReal_norm`,
  `Complex.continuousOn_norm_rpow`, `Complex.isPlurisubharmonicOn_norm_rpow`: continuity and
  plurisubharmonicity of `log ‖f‖` and `‖f‖ ^ p` (`0 < p`) for holomorphic `f : V → ℂ` on open
  sets, proved via Jensen's formula on unit disc slices.
* `Complex.IsPlurisubharmonicOn.eq_of_le_of_isConnected`,
  `Complex.IsPlurisubharmonicOn.exists_mem_frontier_forall_le`,
  `Complex.IsPlurisubharmonicOn.exists_mem_frontier_forall_le_lt_top`: strong maximum principle on
  connected open sets and compact boundary maximum principle on nonempty compact subsets of
  nontrivial complex normed spaces.
* `Complex.exists_isPlurisubharmonicOn_and_not_isPlurisubharmonicOn`: `[Nontrivial V]` positive
  and negative plurisubharmonicity witnesses on nonempty open subsets.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Complex

private lemma neZero_volume_restrict_two_pi :
    NeZero (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
  ⟨fun h ↦ by
    have h0 := Measure.ext_iff.1 h (Ioc 0 (2 * Real.pi)) measurableSet_Ioc
    simp only [Measure.restrict_apply_self, Real.volume_Ioc, FunLike.coe_zero, Pi.zero_apply,
      ENNReal.ofReal_eq_zero] at h0
    linarith [Real.pi_pos]⟩

private lemma average_restrict_two_pi_eq_circleAverage (g : ℂ → ℝ) :
    (⨍ θ, g (circleMap 0 1 θ) ∂volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) =
      Real.circleAverage g 0 1 := by
  rw [Real.circleAverage_eq_intervalAverage, ← uIoc_of_le Real.two_pi_pos.le]

/-! ### Plurisubharmonicity of `log ‖f‖` and `‖f‖ ^ p` for holomorphic functions -/

section Holomorphic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private lemma analyticOnNhd_closedBall_slice {U : Set V} (hU : IsOpen U) {f : V → ℂ}
    (hf : DifferentiableOn ℂ f U) {z v : V}
    (hD : (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ U) :
    AnalyticOnNhd ℂ (fun ζ : ℂ ↦ f (z + ζ • v)) (closedBall (0 : ℂ) 1) := by
  let h : ℂ → V := fun ζ ↦ z + ζ • v
  have hh_diff : Differentiable ℂ h := fun _ ↦
    (differentiableAt_const z).add (differentiableAt_id.smul_const v)
  intro ζ hζ
  exact ((hf.comp hh_diff.differentiableOn (mapsTo_preimage h U)).analyticOnNhd
    (hU.preimage hh_diff.continuous)) ζ (hD (mem_image_of_mem h hζ))

private lemma jensen_log_norm_le_and_ae_ne_zero {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1)) (hg0 : g 0 ≠ 0) :
    Real.log ‖g 0‖ ≤ Real.circleAverage (fun ζ ↦ Real.log ‖g ζ‖) 0 1 ∧
      (∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)), g (circleMap 0 1 θ) ≠ 0) := by
  have hg' : AnalyticOnNhd ℂ g (closedBall 0 |(1 : ℝ)|) := by simpa using hg
  have hj := hg'.circleAverage_log_norm (R := 1) hg0
  have hdiv_nonneg : 0 ≤ ∑ᶠ u, (MeromorphicOn.divisor g (closedBall 0 |(1 : ℝ)|) u : ℝ) *
      Real.log (1 * ‖(0 : ℂ) - u‖⁻¹) := by
    refine finsum_nonneg fun u ↦ ?_
    by_cases hu : u ∈ closedBall (0 : ℂ) |(1 : ℝ)|
    · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hg' u) ?_
      by_cases hu0 : u = 0
      · subst hu0; simp
      · refine Real.log_nonneg ?_
        have hpos : 0 < ‖(0 : ℂ) - u‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hu0))
        rw [one_mul, ← one_div, one_le_div hpos]
        simpa [dist_eq_norm'] using hu
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  have hne_top : ∀ u ∈ closedBall (0 : ℂ) 1, meromorphicOrderAt g u ≠ ⊤ := fun u hu ↦ by
    have h0_ne : meromorphicOrderAt g 0 ≠ ⊤ := by
      rw [(hg 0 (by simp)).meromorphicOrderAt_eq, (hg 0 (by simp)).analyticOrderAt_eq_zero.2 hg0]
      simp
    exact (hg.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall
      ⟨nonempty_closedBall.2 zero_le_one, (convex_closedBall 0 1).isPreconnected⟩).1
      ⟨⟨0, by simp⟩, h0_ne⟩ ⟨u, hu⟩
  have hcod : ∀ᶠ ζ in codiscreteWithin (sphere (0 : ℂ) |(1 : ℝ)|), g ζ ≠ 0 :=
    codiscreteWithin_mono (by simpa using (sphere_subset_closedBall : sphere (0 : ℂ) 1 ⊆ _))
      (hg.meromorphicOn.codiscreteWithin_setOfPred_ne_zero hne_top)
  have hae : ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)), g (circleMap 0 1 θ) ≠ 0 :=
    ae_restrict_le_codiscreteWithin measurableSet_Ioc
      (codiscreteWithin_mono (subset_univ _) ((circleMap_preimage_codiscrete one_ne_zero) hcod))
  exact ⟨by linarith, hae⟩

/-- If `f : V → ℂ` is complex differentiable on `U` and `0 < p`, then `z ↦ ‖f z‖ ^ p` is continuous
on `U`. -/
theorem continuousOn_norm_rpow {f : V → ℂ} {U : Set V} (hf : DifferentiableOn ℂ f U)
    {p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun z ↦ ‖f z‖ ^ p) U :=
  hf.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le

/-- **Plurisubharmonicity of `‖f‖ ^ p`.** If `U ⊆ V` is open, `f : V → ℂ` is complex differentiable
on `U`, and `0 < p`, then `z ↦ ((‖f z‖ ^ p : ℝ) : EReal)` is plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_norm_rpow {f : V → ℂ} {U : Set V}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {p : ℝ} (hp : 0 < p) :
    IsPlurisubharmonicOn (fun z ↦ ((‖f z‖ ^ p : ℝ) : EReal)) U := by
  refine (isPlurisubharmonicOn_coe_iff (continuousOn_norm_rpow hf hp)).2 fun z _ v hD ↦ ?_
  let g : ℂ → ℂ := fun ζ ↦ f (z + ζ • v)
  have hg : AnalyticOnNhd ℂ g (closedBall 0 1) := analyticOnNhd_closedBall_slice hU hf hD
  by_cases hg0 : g 0 = 0
  · have hfz : f z = 0 := by simpa [g] using hg0
    simp only [hfz, norm_zero, Real.zero_rpow hp.ne']
    exact Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ by positivity
  · obtain ⟨hlog, hae⟩ := jensen_log_norm_le_and_ae_ne_zero hg hg0
    let μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
    have : NeZero μ := neZero_volume_restrict_two_pi
    have hc : CircleIntegrable (fun ζ ↦ Real.log ‖g ζ‖) 0 1 :=
      (hg.mono (by simpa using sphere_subset_closedBall)).meromorphicOn.circleIntegrable_log_norm
    have hint_log : Integrable (fun θ ↦ p * Real.log ‖g (circleMap 0 1 θ)‖) μ :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).1 hc).const_mul p
    have hcont_rpow : Continuous fun θ ↦ ‖g (circleMap 0 1 θ)‖ ^ p :=
      (hg.continuousOn.comp_continuous (by fun_prop) fun θ ↦
        sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ)).norm.rpow_const
        fun _ ↦ Or.inr hp.le
    have hae_exp : (Real.exp ∘ fun θ ↦ p * Real.log ‖g (circleMap 0 1 θ)‖) =ᵐ[μ]
        fun θ ↦ ‖g (circleMap 0 1 θ)‖ ^ p := by
      filter_upwards [hae] with θ hθ
      simp only [Function.comp_apply]
      rw [Real.rpow_def_of_pos (norm_pos_iff.2 hθ), mul_comm]
    have hconv := convexOn_exp.map_average_le Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ mem_univ _) hint_log
      (((hcont_rpow.intervalIntegrable 0 (2 * Real.pi)).1).congr hae_exp.symm)
    have havg_exp : (⨍ θ, Real.exp (p * Real.log ‖g (circleMap 0 1 θ)‖) ∂μ) =
        Real.circleAverage (fun ζ ↦ ‖g ζ‖ ^ p) 0 1 := by
      change (⨍ θ, (Real.exp ∘ fun θ ↦ p * Real.log ‖g (circleMap 0 1 θ)‖) θ ∂μ) = _
      rw [average_congr hae_exp]
      exact average_restrict_two_pi_eq_circleAverage (fun ζ ↦ ‖g ζ‖ ^ p)
    have havg_log : (⨍ θ, p * Real.log ‖g (circleMap 0 1 θ)‖ ∂μ) =
        p * Real.circleAverage (fun ζ ↦ Real.log ‖g ζ‖) 0 1 := by
      rw [average_const_mul]
      exact congrArg (p * ·) (average_restrict_two_pi_eq_circleAverage (fun ζ ↦ Real.log ‖g ζ‖))
    rw [havg_log, havg_exp] at hconv
    have hg0_eq : g 0 = f z := by simp [g]
    calc
      ‖f z‖ ^ p = Real.exp (p * Real.log ‖g 0‖) := by
        rw [← hg0_eq, Real.rpow_def_of_pos (norm_pos_iff.2 hg0), mul_comm]
      _ ≤ Real.exp (p * Real.circleAverage (fun ζ ↦ Real.log ‖g ζ‖) 0 1) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlog hp.le)
      _ ≤ Real.circleAverage (fun ζ ↦ ‖f (z + ζ • v)‖ ^ p) 0 1 := hconv

end Holomorphic

/-! ### Strong and compact boundary maximum principles -/

section MaximumPrinciples

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

end MaximumPrinciples

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

end Witnesses

end Complex
