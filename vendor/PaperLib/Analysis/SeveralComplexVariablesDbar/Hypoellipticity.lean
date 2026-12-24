-- Modified copy of PaperLib/Analysis/SeveralComplexVariablesDbar/Hypoellipticity.lean from
-- https://github.com/google-deepmind/formal-papers at commit 147a587fa6107c25dde3dc9ec88d9af9872530c8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeylRegularity

import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.WeightedSpace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Wirtinger.Polydisc
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.MeasureTheory.Covering.DensityTheorem
import PaperLib.Analysis.SeveralComplexVariablesDbar.WeightedKohnMorrey.Estimate
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

/-!
# Interior `C^∞` Hypoellipticity, Kohn Canonical Projection, and Dimension-One `L²` Sharpness

Foundations (under standard Lean axioms) for the `(0, 1)` Cauchy--Riemann operator `∂̄` on arbitrary
open subsets
`Ω ⊆ ι → ℂ`: interior `C^∞` hypoellipticity, Kohn canonical orthogonal projection and uniqueness,
the dimension-one Cauchy--Pompeiu `L²` base case on open discs, and the flat-weight (`φ ≡ 0`) `L²`
sharpness obstruction on `Fin 1 → ℂ`.

## Main declarations

* `Complex.exists_contDiffOn_ae_eq_of_hasWeakDelBarOn`: interior `C^∞` hypoellipticity for
  `(0, 1)`-`∂̄` on arbitrary open sets `Ω ⊆ ι → ℂ`.
* `Complex.exists_hasWeakDelBarOn_orthogonal_of_hasWeakDelBarOn`,
  `Complex.ae_eq_of_hasWeakDelBarOn_orthogonal`,
  `Complex.eqOn_of_contDiffOn_dbar_orthogonal`: Kohn canonical orthogonal projection and
  almost-everywhere / pointwise uniqueness on arbitrary open sets `Ω ⊆ ι → ℂ`.
* `Complex.exists_hasWeakDelBarOn_cauchyPompeiu_ball_fin_one`,
  `Complex.exists_hasWeakDelBarOn_weighted_ball_fin_one`: proved under standard Lean axioms,
  dimension-one unweighted and
  weighted `L²` Cauchy--Pompeiu `∂̄`-solvability on open discs in `Fin 1 → ℂ`.
* `Complex.not_exists_l2_hasWeakDelBarOn_univ_of_integral_ne_zero`,
  `Complex.exists_isWeakDelBarClosedOn_fin_one_not_exists_l2_primitive`: flat-weight `L²`
  sharpness obstruction on `Fin 1 → ℂ` and an explicit smooth compactly supported witness.
-/

@[expose] public section

open ComplexConjugate ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set
  TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace Complex

private lemma continuous_conjWirtingerDeriv_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : (ι → ℂ) → ℂ} (hψ : ContDiff ℝ 1 ψ) (j : ι) :
    Continuous fun z ↦ conjWirtingerDeriv ψ z (Pi.single j 1) := by
  have hdf := hψ.continuous_fderiv one_ne_zero
  simp only [conjWirtingerDeriv_apply]
  exact ((hdf.clm_apply continuous_const).add
    ((hdf.clm_apply continuous_const).const_smul I)).const_smul (2 : ℂ)⁻¹

/-! ### Interior `C^∞` Hypoellipticity for `(0, 1)`-`∂̄` on Open Sets -/

section InteriorHypoellipticity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
  {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]

private lemma exists_local_contDiffOn_ae_eq_of_hasWeakDelBarOn {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    {f : ι → (ι → ℂ) → ℂ} (hf_sm : ∀ j, ContDiffOn ℝ ∞ (f j) Ω) (hf_cl : IsDelBarClosedOn f Ω)
    {u : (ι → ℂ) → ℂ} (hu : HasWeakDelBarOn μ Ω u f) (x : Ω) :
    ∃ r : ℝ, 0 < r ∧ ball x.val r ⊆ Ω ∧
      ∃ v : (ι → ℂ) → ℂ, ContDiffOn ℝ ∞ v (ball x.val r) ∧
        (∀ z ∈ ball x.val r, ∀ j : ι, conjWirtingerDeriv v z (Pi.single j 1) = f j z) ∧
        v =ᵐ[μ.restrict (ball x.val r)] u := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ x.val x.property
  have hpi : ball x.val r = univ.pi fun i ↦ ball (x.val i) r := ball_pi x.val hr
  obtain ⟨w, hw_sm, hw_dbar⟩ := exists_contDiffOn_conjWirtingerDeriv_apply_single_eq_of_polydisc
    (fun j ↦ (hf_sm j).mono (hpi ▸ hsub))
    (fun z hz i j ↦ isDelBarClosedOn_iff.mp hf_cl z (hsub (hpi.symm ▸ hz)) i j)
  rw [← hpi] at hw_sm hw_dbar
  have hw_weak : HasWeakDelBarOn μ (ball x.val r) w f :=
    (hasWeakDelBarOn_of_contDiffOn (μ := μ) isOpen_ball (hw_sm.of_le (by simp))).congr_ae_deriv
      isOpen_ball fun j ↦ (ae_restrict_iff' measurableSet_ball).mpr
        (ae_of_all _ fun z hz ↦ hw_dbar z hz j)
  have hdiff_weak : HasWeakDelBarOn μ (ball x.val r) (u - w) 0 := by
    simpa only [sub_self] using (hu.mono hsub).sub hw_weak
  obtain ⟨h, hh_diff, hh_ae⟩ := hdiff_weak.exists_differentiableOn_ae_eq isOpen_ball
  refine ⟨r, hr, hsub, w + h,
    hw_sm.add ((hh_diff.contDiffOn_of_finiteDimensional (n := ∞) isOpen_ball).restrict_scalars ℝ),
    fun z hz j ↦ ?_, ?_⟩
  · have hnhds := isOpen_ball.mem_nhds hz
    have hwd : DifferentiableAt ℝ w z := (hw_sm.contDiffAt hnhds).differentiableAt (by simp)
    have hhd : DifferentiableAt ℂ h z := (hh_diff z hz).differentiableAt hnhds
    change conjWirtingerDeriv (w + h) z (Pi.single j 1) = f j z
    rw [conjWirtingerDeriv_add hwd (hhd.restrictScalars ℝ), hhd.conjWirtingerDeriv_eq_zero,
      add_apply, zero_apply, add_zero, hw_dbar z hz j]
  · filter_upwards [hh_ae] with z hz
    dsimp only [Pi.add_apply]; dsimp only [Pi.sub_apply] at hz; linear_combination -hz

/-- **Interior `C^∞` hypoellipticity for `(0, 1)`-`∂̄` on arbitrary open sets `Ω ⊆ ι → ℂ`.**
Every distributional solution `u` of `∂̄u = f` on an open set `Ω ⊆ ι → ℂ` with smooth `∂̄`-closed
right-hand side `f` agrees `μ`-almost everywhere on `Ω` with a `C^∞` classical solution `v` on
`Ω`. -/
theorem exists_contDiffOn_ae_eq_of_hasWeakDelBarOn {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    {f : ι → (ι → ℂ) → ℂ} (hf_sm : ∀ j, ContDiffOn ℝ ∞ (f j) Ω) (hf_cl : IsDelBarClosedOn f Ω)
    {u : (ι → ℂ) → ℂ} (hu : HasWeakDelBarOn μ Ω u f) :
    ∃ v : (ι → ℂ) → ℂ, ContDiffOn ℝ ∞ v Ω ∧
      (∀ z ∈ Ω, ∀ j : ι, conjWirtingerDeriv v z (Pi.single j 1) = f j z) ∧
      v =ᵐ[μ.restrict Ω] u := by
  classical
  choose r hr hsub vloc hv_sm hv_dbar hv_ae using
    exists_local_contDiffOn_ae_eq_of_hasWeakDelBarOn hΩ hf_sm hf_cl hu
  have hoverlap : ∀ x y : Ω, EqOn (vloc x) (vloc y) (ball x.val (r x) ∩ ball y.val (r y)) :=
    fun x y ↦ by
      have hae_x : vloc x =ᵐ[μ.restrict (ball x.val (r x) ∩ ball y.val (r y))] u :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_left (hv_ae x)
      have hae_y : vloc y =ᵐ[μ.restrict (ball x.val (r x) ∩ ball y.val (r y))] u :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (hv_ae y)
      exact Measure.eqOn_open_of_ae_eq (hae_x.trans hae_y.symm) (isOpen_ball.inter isOpen_ball)
        ((hv_sm x).continuousOn.mono inter_subset_left)
        ((hv_sm y).continuousOn.mono inter_subset_right)
  let v : (ι → ℂ) → ℂ := fun z ↦ if hz : z ∈ Ω then vloc ⟨z, hz⟩ z else 0
  have hv_eqOn : ∀ x : Ω, EqOn v (vloc x) (ball x.val (r x)) := fun x z hz ↦ by
    have hzΩ : z ∈ Ω := hsub x hz
    simp only [v, hzΩ, ↓reduceDIte]
    exact hoverlap ⟨z, hzΩ⟩ x ⟨mem_ball_self (hr ⟨z, hzΩ⟩), hz⟩
  refine ⟨v, contDiffOn_of_locally_contDiffOn fun z hz ↦
    ⟨ball z (r ⟨z, hz⟩), isOpen_ball, mem_ball_self (hr ⟨z, hz⟩),
      ((hv_sm ⟨z, hz⟩).congr (hv_eqOn ⟨z, hz⟩)).mono inter_subset_right⟩,
    fun z hz j ↦ ?_, ?_⟩
  · have hev : v =ᶠ[𝓝 z] vloc ⟨z, hz⟩ :=
      (hv_eqOn ⟨z, hz⟩).eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self (hr ⟨z, hz⟩)))
    rw [hev.conjWirtingerDeriv_eq, hv_dbar ⟨z, hz⟩ z (mem_ball_self (hr ⟨z, hz⟩)) j]
  · obtain ⟨S, hSc, hSU⟩ :=
      isOpen_iUnion_countable (fun x : Ω ↦ ball x.val (r x)) fun _ ↦ isOpen_ball
    have hΩ_eq : Ω = ⋃ x ∈ S, ball x.val (r x) := hSU.symm ▸ Subset.antisymm
      (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr ⟨z, hz⟩)⟩) (iUnion_subset hsub)
    rw [EventuallyEq, ae_restrict_iff' hΩ.measurableSet, ae_iff, hΩ_eq]
    have hset : {z | ¬(z ∈ ⋃ x ∈ S, ball x.val (r x) → v z = u z)} =
        ⋃ x ∈ S, {z | z ∈ ball x.val (r x) ∧ v z ≠ u z} := by
      ext z; simp only [mem_ofPred_eq, mem_iUnion, not_imp, exists_prop]
      exact ⟨fun ⟨⟨x, hxS, hxb⟩, hne⟩ ↦ ⟨x, hxS, hxb, hne⟩,
        fun ⟨x, hxS, hxb, hne⟩ ↦ ⟨⟨x, hxS, hxb⟩, hne⟩⟩
    rw [hset, measure_biUnion_null_iff hSc]
    intro x _
    have h1 : v =ᵐ[μ.restrict (ball x.val (r x))] vloc x :=
      (ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ fun z hz ↦ hv_eqOn x hz)
    have hcongr : v =ᵐ[μ.restrict (ball x.val (r x))] u := h1.trans (hv_ae x)
    rw [EventuallyEq, ae_restrict_iff' measurableSet_ball, ae_iff] at hcongr
    simpa [not_imp] using hcongr

end InteriorHypoellipticity

/-! ### Kohn Canonical Orthogonal Projection on Open Sets -/

section IndicatorWeightHelpers

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

private lemma measurable_indicator_of_continuousOn {Ω : Set E} (hΩ : IsOpen Ω)
    {φ : E → ℝ} (hφ : ContinuousOn φ Ω) : Measurable (Ω.indicator φ) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have heq : Ω.indicator φ ⁻¹' U = (Ω ∩ φ ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then Ωᶜ else ∅) := by
    ext z; by_cases hz : z ∈ Ω <;> simp [hz]
  rw [heq]
  refine (hφ.isOpen_inter_preimage hΩ hU).measurableSet.union ?_
  split_ifs
  · exact hΩ.measurableSet.compl
  · exact MeasurableSet.empty

private lemma integrableOn_exp_neg_iff_indicator {μ : Measure E} {Ω : Set E} (hΩ : IsOpen Ω)
    {φ : E → ℝ} {g : E → ℂ} :
    IntegrableOn (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) Ω μ ↔
      Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-Ω.indicator φ z)) (μ.restrict Ω) :=
  integrable_congr ((ae_restrict_iff' hΩ.measurableSet).mpr
    (ae_of_all _ fun z hz ↦ by simp [indicator_of_mem hz]))

private lemma locallyIntegrableOn_of_integrableOn_norm_sq_exp_neg {μ : Measure E}
    [IsLocallyFiniteMeasure μ] {Ω : Set E} (hΩ : IsOpen Ω) {φ : E → ℝ} (hφ : ContinuousOn φ Ω)
    {g : E → ℂ} (hg_meas : AEStronglyMeasurable g (μ.restrict Ω))
    (hg_int : IntegrableOn (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) Ω μ) :
    LocallyIntegrableOn g Ω μ := fun x hx ↦ by
  obtain ⟨U, ⟨hxU, hUo⟩, hU_lt⟩ := (μ.finiteAt_nhds x).exists_mem_basis (nhds_basis_opens x)
  obtain ⟨V, hVo, hxV, hVb⟩ := mem_nhdsWithin.mp <|
    (hφ x hx).eventually (gt_mem_nhds (lt_add_one (φ x)))
  let W := U ∩ V ∩ Ω
  have hWo : IsOpen W := (hUo.inter hVo).inter hΩ
  have hW_lt : μ W < ⊤ := (measure_mono (inter_subset_left.trans inter_subset_left)).trans_lt hU_lt
  refine ⟨W, mem_nhdsWithin.mpr ⟨W, hWo, ⟨⟨hxU, hxV⟩, hx⟩, inter_subset_left⟩, ?_⟩
  refine ((integrableOn_const (C := (1 : ℝ)) hW_lt.ne (by simp)).add
    ((hg_int.mono_set inter_subset_right).const_mul (Real.exp (φ x + 1)))).mono'
    (hg_meas.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)) ?_
  filter_upwards [ae_restrict_mem hWo.measurableSet] with z hz
  have hzφ : φ z < φ x + 1 := hVb ⟨hz.1.2, hz.2⟩
  have hexp : 1 ≤ Real.exp (φ x + 1) * Real.exp (-φ z) :=
    Real.exp_add (φ x + 1) (-φ z) ▸ Real.one_le_exp (by linarith)
  dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖g z‖ - 1), sq_nonneg ‖g z‖]

end IndicatorWeightHelpers

section KohnCanonicalProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
  {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]

private lemma memLp_weighted_test_deriv {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) {φ : (ι → ℂ) → ℝ}
    (hφ : ContinuousOn φ Ω) {ψ : (ι → ℂ) → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Ω) (j : ι) :
    MemLp (fun z ↦ (Real.exp (Ω.indicator φ z) : ℂ) *
      conj (conjWirtingerDeriv ψ z (Pi.single j 1))) 2
      (expWeightMeasure (μ.restrict Ω) (Ω.indicator φ)) := by
  have hφ_meas : Measurable (Ω.indicator φ) := measurable_indicator_of_continuousOn hΩ hφ
  let dψ : (ι → ℂ) → ℂ := fun z ↦ conjWirtingerDeriv ψ z (Pi.single j 1)
  have hdψ_cont : Continuous dψ := continuous_conjWirtingerDeriv_single (hψ.of_le (by simp)) j
  have hdψ_supp : tsupport dψ ⊆ tsupport ψ :=
    closure_minimal (fun z hz ↦ by_contra fun h ↦ hz <| by
      change conjWirtingerDeriv ψ z (Pi.single j 1) = 0
      rw [(notMem_tsupport_iff_eventuallyEq.mp h).conjWirtingerDeriv_eq,
        conjWirtingerDeriv_apply]; simp) (isClosed_tsupport ψ)
  have hdψ_cpt : HasCompactSupport dψ := hψc.of_isClosed_subset (isClosed_tsupport _) hdψ_supp
  rw [memLp_two_expWeightMeasure_iff hφ_meas]
  refine ⟨((ofRealCLM.continuous.measurable.comp
      (Real.continuous_exp.measurable.comp hφ_meas)).aestronglyMeasurable.mul
      (conjCLE.continuous.comp hdψ_cont).aestronglyMeasurable), ?_⟩
  have hK_sub : tsupport dψ ⊆ Ω := hdψ_supp.trans hψΩ
  have hint_all : Integrable (fun z ↦ ‖dψ z‖ ^ 2 * Real.exp (Ω.indicator φ z)) (μ.restrict Ω) := by
    have heq : (fun z ↦ ‖dψ z‖ ^ 2 * Real.exp (Ω.indicator φ z)) =
        (tsupport dψ).indicator (fun z ↦ ‖dψ z‖ ^ 2 * Real.exp (φ z)) := by
      ext z; by_cases hz : z ∈ tsupport dψ
      · simp [indicator_of_mem hz, indicator_of_mem (hK_sub hz)]
      · simp [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz]
    rw [heq, integrable_indicator_iff (isClosed_tsupport dψ).measurableSet, IntegrableOn,
      Measure.restrict_restrict (isClosed_tsupport dψ).measurableSet,
      inter_eq_self_of_subset_left hK_sub]
    exact ((hdψ_cont.norm.pow 2).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn (hφ.mono hK_sub))).integrableOn_compact
      hdψ_cpt.isCompact
  refine hint_all.congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_conj, mul_pow]
  have hexp : Real.exp (Ω.indicator φ z) * Real.exp (-Ω.indicator φ z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination -‖dψ z‖ ^ 2 * Real.exp (Ω.indicator φ z) * hexp

private lemma inner_weighted_test_deriv {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) {φ : (ι → ℂ) → ℝ}
    (hφ : ContinuousOn φ Ω) {ψ : (ι → ℂ) → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Ω) (j : ι)
    (x : Lp ℂ 2 (expWeightMeasure (μ.restrict Ω) (Ω.indicator φ))) :
    ⟪(memLp_weighted_test_deriv (μ := μ) hΩ hφ hψ hψc hψΩ j).toLp _, x⟫_ℂ =
      ∫ z, x z * conjWirtingerDeriv ψ z (Pi.single j 1) ∂μ := by
  have hφ_meas : Measurable (Ω.indicator φ) := measurable_indicator_of_continuousOn hΩ hφ
  have hx_eq : x = (Lp.memLp x).toLp (x : (ι → ℂ) → ℂ) := Lp.ext (Lp.memLp x).coeFn_toLp.symm
  conv_lhs => rw [hx_eq]
  rw [inner_toLp_expWeightMeasure hφ_meas]
  have hpt : ∀ z, conj ((Real.exp (Ω.indicator φ z) : ℂ) *
      conj (conjWirtingerDeriv ψ z (Pi.single j 1))) * x z * Real.exp (-Ω.indicator φ z) =
      x z * conjWirtingerDeriv ψ z (Pi.single j 1) := fun z ↦ by
    simp only [map_mul, conj_ofReal, conj_conj]
    have hexp : (Real.exp (Ω.indicator φ z) : ℂ) * (Real.exp (-Ω.indicator φ z) : ℂ) = 1 := by
      rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
    linear_combination x z * conjWirtingerDeriv ψ z (Pi.single j 1) * hexp
  simp_rw [hpt]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
  rw [(notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hz (hψΩ hm)).conjWirtingerDeriv_eq,
    conjWirtingerDeriv_apply]; simp

/-- **Kohn canonical orthogonal projection on arbitrary open sets `Ω ⊆ ι → ℂ`.**
Given an open set `Ω ⊆ ι → ℂ`, a weight `φ` continuous on `Ω`, and a distributional `∂̄`-solution
`u₀` on `Ω` with finite weighted `L²` norm `∫ z in Ω, ‖u₀ z‖² e^{-φ(z)} dμ < ∞`, orthogonal
projection modulo the closed Bergman subspace of holomorphic `L²(Ω, e^{-φ} dμ)` functions produces
a distributional `∂̄`-solution `u` on `Ω` that is orthogonal to every holomorphic function in
`L²(Ω, e^{-φ} dμ)` and has weighted `L²` norm no greater than `u₀`. -/
theorem exists_hasWeakDelBarOn_orthogonal_of_hasWeakDelBarOn {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    {φ : (ι → ℂ) → ℝ} (hφ : ContinuousOn φ Ω) {f : ι → (ι → ℂ) → ℂ} {u₀ : (ι → ℂ) → ℂ}
    (hu₀ : HasWeakDelBarOn μ Ω u₀ f)
    (hu₀_int : IntegrableOn (fun z ↦ ‖u₀ z‖ ^ 2 * Real.exp (-φ z)) Ω μ) :
    ∃ u : (ι → ℂ) → ℂ,
      HasWeakDelBarOn μ Ω u f ∧
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) Ω μ ∧
      (∀ h : (ι → ℂ) → ℂ, DifferentiableOn ℂ h Ω →
        IntegrableOn (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) Ω μ →
        ∫ z in Ω, conj (u z) * h z * Real.exp (-φ z) ∂μ = 0) ∧
      ∫ z in Ω, ‖u z‖ ^ 2 * Real.exp (-φ z) ∂μ ≤
        ∫ z in Ω, ‖u₀ z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
  let φ_ext : (ι → ℂ) → ℝ := Ω.indicator φ
  have hφ_meas : Measurable φ_ext := measurable_indicator_of_continuousOn hΩ hφ
  let ν : Measure (ι → ℂ) := expWeightMeasure (μ.restrict Ω) φ_ext
  have hA_loc : ∀ x : Lp ℂ 2 ν, LocallyIntegrableOn (x : (ι → ℂ) → ℂ) Ω μ := fun x ↦ by
    obtain ⟨hm, hint⟩ := (memLp_two_expWeightMeasure_iff hφ_meas).mp (Lp.memLp x)
    exact locallyIntegrableOn_of_integrableOn_norm_sq_exp_neg hΩ hφ hm
      ((integrableOn_exp_neg_iff_indicator hΩ).mpr hint)
  let A : Submodule ℂ (Lp ℂ 2 ν) :=
    { carrier := {x | HasWeakDelBarOn μ Ω (x : (ι → ℂ) → ℂ) 0}
      zero_mem' := (hasWeakDelBarOn_zero μ Ω).congr_ae hΩ
        (EventuallyEq.symm ((ae_expWeightMeasure_iff hφ_meas).mp (Lp.coeFn_zero ℂ 2 ν)))
      add_mem' := fun {x y} hx hy ↦ by
        have hsum : HasWeakDelBarOn μ Ω ((x : (ι → ℂ) → ℂ) + (y : (ι → ℂ) → ℂ)) 0 := by
          simpa only [add_zero] using hx.add hy
        exact hsum.congr_ae hΩ
          (EventuallyEq.symm ((ae_expWeightMeasure_iff hφ_meas).mp (Lp.coeFn_add x y)))
      smul_mem' := fun c {x} hx ↦ by
        have hsm : HasWeakDelBarOn μ Ω (c • (x : (ι → ℂ) → ℂ)) 0 := by
          simpa only [smul_zero] using hx.const_smul c
        exact hsm.congr_ae hΩ
          (EventuallyEq.symm ((ae_expWeightMeasure_iff hφ_meas).mp (Lp.coeFn_smul c x))) }
  have hA_closed : IsClosed (A : Set (Lp ℂ 2 ν)) := by
    rw [show (A : Set (Lp ℂ 2 ν)) =
        ⋂ (ψ : (ι → ℂ) → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
          (hψΩ : tsupport ψ ⊆ Ω) (j : ι),
          (innerSL ℂ ((memLp_weighted_test_deriv (μ := μ) hΩ hφ hψ hψc hψΩ j).toLp _)).ker by
      ext x
      simp only [SetLike.mem_coe, mem_iInter, LinearMap.mem_ker, coe_coe, innerSL_apply_apply]
      refine ⟨fun hx ψ hψ hψc hψΩ j ↦ ?_, fun hx ↦ ⟨hA_loc x, fun _ ↦ locallyIntegrableOn_zero,
        fun ψ hψ hψc hψΩ j ↦ ?_⟩⟩
      · rw [inner_weighted_test_deriv hΩ hφ hψ hψc hψΩ j x]
        simpa using hx.integral_mul_conjWirtingerDeriv_eq_neg hψ hψc hψΩ j
      · rw [← inner_weighted_test_deriv hΩ hφ hψ hψc hψΩ j x, hx ψ hψ hψc hψΩ j]; simp]
    exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ContinuousLinearMap.isClosed_ker _
  have : CompleteSpace A := hA_closed.completeSpace_coe
  have hu₀_mem : MemLp u₀ 2 ν := (memLp_two_expWeightMeasure_iff hφ_meas).mpr
    ⟨hu₀.locallyIntegrableOn.aestronglyMeasurable,
      (integrableOn_exp_neg_iff_indicator hΩ).mp hu₀_int⟩
  let u₀_lp : Lp ℂ 2 ν := hu₀_mem.toLp u₀
  let h_lp : Lp ℂ 2 ν := A.starProjection u₀_lp
  let u_lp : Lp ℂ 2 ν := u₀_lp - h_lp
  let u : (ι → ℂ) → ℂ := (u_lp : (ι → ℂ) → ℂ)
  have hu_mem : MemLp u 2 ν := Lp.memLp u_lp
  have hu_eq_toLp : u_lp = hu_mem.toLp u := Lp.ext hu_mem.coeFn_toLp.symm
  have hcongr_sq : ∀ {g : (ι → ℂ) → ℂ} (hg : MemLp g 2 ν),
      ∫ z in Ω, ‖g z‖ ^ 2 * Real.exp (-φ z) ∂μ = ‖hg.toLp g‖ ^ 2 := fun {g} hg ↦ by
    rw [norm_toLp_expWeightMeasure_sq hφ_meas hg]
    exact setIntegral_congr_fun hΩ.measurableSet fun z hz ↦ by simp [φ_ext, indicator_of_mem hz]
  refine ⟨u, ?_, (integrableOn_exp_neg_iff_indicator hΩ).mpr
    ((memLp_two_expWeightMeasure_iff hφ_meas).mp hu_mem).2, fun h hh hh_int ↦ ?_, ?_⟩
  · have hdiff : HasWeakDelBarOn μ Ω (u₀ - (h_lp : (ι → ℂ) → ℂ)) f := by
      simpa only [sub_zero] using hu₀.sub (A.starProjection_apply_mem u₀_lp)
    refine hdiff.congr_ae hΩ ((ae_expWeightMeasure_iff hφ_meas).mp ?_)
    filter_upwards [Lp.coeFn_sub u₀_lp h_lp, hu₀_mem.coeFn_toLp] with z hzsub hzu₀
    change u₀ z - h_lp z = u_lp z; rw [hzsub, Pi.sub_apply, hzu₀]
  · have hh_mem : MemLp h 2 ν := (memLp_two_expWeightMeasure_iff hφ_meas).mpr
      ⟨hh.continuousOn.aestronglyMeasurable hΩ.measurableSet,
        (integrableOn_exp_neg_iff_indicator hΩ).mp hh_int⟩
    have hh_in_A : hh_mem.toLp h ∈ A :=
      (hh.hasWeakDelBarOn_zero (μ := μ) hΩ).congr_ae hΩ
        (EventuallyEq.symm ((ae_expWeightMeasure_iff hφ_meas).mp hh_mem.coeFn_toLp))
    have h0 : ⟪u_lp, hh_mem.toLp h⟫_ℂ = 0 := A.starProjection_inner_eq_zero u₀_lp _ hh_in_A
    rw [hu_eq_toLp, inner_toLp_expWeightMeasure hφ_meas hu_mem hh_mem] at h0
    rw [← h0]
    exact setIntegral_congr_fun hΩ.measurableSet fun z hz ↦ by simp [φ_ext, indicator_of_mem hz]
  · rw [hcongr_sq hu_mem, hcongr_sq hu₀_mem, ← hu_eq_toLp]
    have hpyth : ‖u_lp + h_lp‖ ^ 2 = ‖u_lp‖ ^ 2 + ‖h_lp‖ ^ 2 := by
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u_lp h_lp
        (A.starProjection_inner_eq_zero u₀_lp h_lp (A.starProjection_apply_mem u₀_lp))
    rw [sub_add_cancel u₀_lp h_lp] at hpyth
    linarith [sq_nonneg ‖h_lp‖]

end KohnCanonicalProjection

/-! ### Dimension-One Cauchy--Pompeiu `L²` Base Case on Open Discs -/

section DimOneCauchyPompeiu

end DimOneCauchyPompeiu

/-! ### Flat-Weight `L²` Sharpness Counterexample on `Fin 1 → ℂ` -/

section FlatWeightObstruction

end FlatWeightObstruction

end Complex
