module

public import KahlerExtension.Ambient.Division
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviProblem

/-!
# Division on pseudoconvex sets from the additive Cousin problem

For the proof of Lemma 6.4. The two definitions of pseudoconvexity, of this library and
of TauCeti, are compared. The division property is proved for every pseudoconvex open
set by induction on the dimension. Coefficients on a hyperplane section through the
missed point are extended by the additive Cousin problem for two open sets, which the
vendored PaperLib solves on pseudoconvex sets. This replaces the Skoda division theorem
of the manuscript.
-/

public section

noncomputable section

open Set MeasureTheory Metric Module Topology Filter
open scoped ContDiff

namespace KahlerExtension

/-! ## The two definitions of pseudoconvexity -/

/-- Haar averages on the unit circle are circle averages. -/
theorem circleLaw_integral_eq_circleAverage {f : ℂ → ℝ}
    (hf : ContinuousOn f (sphere (0 : ℂ) 1)) :
    (∫ a : Circle, f (a : ℂ) ∂circleLaw) = Real.circleAverage f 0 1 := by
  let F : ℝ → Circle → ℝ := fun θ a => f (circleMap 0 1 θ * (a : ℂ))
  have hmap : Continuous (fun p : ℝ × Circle => circleMap 0 1 p.1 * (p.2 : ℂ)) := by fun_prop
  have hcont : Continuous (Function.uncurry F) := by
    apply hf.comp_continuous hmap
    intro p
    simp [norm_circleMap_zero]
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc 0 (2 * Real.pi))).prod circleLaw) := by
    have hi := (hcont.continuousOn.integrableOn_compact (μ := volume.prod circleLaw)
      ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod isCompact_univ)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self (Subset.rfl : (univ : Set Circle) ⊆ univ))
    simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] using hi
  have hθ (θ : ℝ) : (∫ a : Circle, F θ a ∂circleLaw) = ∫ a : Circle, f (a : ℂ) ∂circleLaw := by
    let c : Circle := ⟨circleMap 0 1 θ, by
      simp [Submonoid.unitSphere, norm_circleMap_zero]⟩
    exact circleLaw_integral_mul (fun a : Circle => f (a : ℂ)) c
  have ha (a : Circle) : (∫ θ in Ioc 0 (2 * Real.pi), F θ a) =
      2 * Real.pi * Real.circleAverage f 0 1 := by
    obtain ⟨η, rfl⟩ := Circle.exp_surjective a
    rw [Real.circleAverage_eq_integral_add η, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    apply integral_congr_ae
    filter_upwards with θ
    simp [F, circleMap, add_mul, Complex.exp_add]
  have hswap := integral_integral_swap hint
  simp_rw [hθ, ha] at hswap
  simp only [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc,
    probReal_univ, smul_eq_mul, one_mul, sub_zero] at hswap
  rw [max_eq_left (by positivity)] at hswap
  exact mul_left_cancel₀ (by positivity) hswap

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- For continuous real functions the library definition of
plurisubharmonicity implies the PaperLib definition. -/
theorem IsPSHOn.toComplex {u : E → ℝ} {U : Set E} (hu : ContinuousOn u U)
    (h : IsPSHOn (fun z => (u z : EReal)) U) :
    Complex.IsPlurisubharmonicOn (fun z => (u z : EReal)) U := by
  rw [Complex.isPlurisubharmonicOn_coe_iff hu]
  intro z hz v hD
  have hdisc : ∀ a : ℂ, ‖a‖ ≤ 1 → z + a • v ∈ U := fun a ha =>
    hD ⟨a, by simpa using ha, rfl⟩
  have hcont : ContinuousOn (fun a : ℂ => u (z + a • v)) (closedBall 0 1) := by
    apply hu.comp (by fun_prop)
    intro a ha
    exact hdisc a (by simpa using ha)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image hcont
  have hb : ∀ a : ℂ, ‖a‖ ≤ 1 → u (z + a • v) ≤ M := fun a ha =>
    hM ⟨a, by simpa using ha, rfl⟩
  have hx : u z ≤ M := by simpa using hb 0 (by simp)
  have hc : Continuous (fun a : Circle => u (z + (a : ℂ) • v)) :=
    hcont.comp_continuous continuous_subtypeVal (fun a => by simp)
  have hi : Integrable (fun a : Circle => u (z + (a : ℂ) • v)) circleLaw :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd := h.2.2 z v hdisc M (fun a ha => EReal.coe_le_coe_iff.mpr (hb a ha))
  have hval : (fun a : Circle => deficit M (fun z => (u z : EReal)) (z + (a : ℂ) • v)) =
      fun a : Circle => ENNReal.ofReal (M - u (z + (a : ℂ) • v)) := by
    funext a
    simp [deficit, ← EReal.coe_sub]
  have hint : (∫⁻ a : Circle, ENNReal.ofReal (M - u (z + (a : ℂ) • v)) ∂circleLaw) =
      ENNReal.ofReal (∫ a : Circle, (M - u (z + (a : ℂ) • v)) ∂circleLaw) :=
    (ofReal_integral_eq_lintegral_ofReal ((integrable_const M).sub hi)
      (Eventually.of_forall fun a => sub_nonneg.mpr (hb a (by simp)))).symm
  rw [hval, hint] at hd
  simp only [deficit, ← EReal.coe_sub, EReal.real_coe_toENNReal] at hd
  rw [ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hx),
    integral_sub (integrable_const M) hi] at hd
  rw [← circleLaw_integral_eq_circleAverage (hcont.mono sphere_subset_closedBall)]
  simp at hd
  linarith

/-- A pseudoconvex set in the sense of this library is pseudoconvex in the sense of PaperLib. -/
theorem IsPseudoconvex.toComplex {Ω : Set E} (h : IsPseudoconvex Ω) :
    Complex.IsPseudoconvex Ω := by
  obtain ⟨ho, u, hu, hpsh, hc⟩ := h
  exact ⟨ho, u, hu, hpsh.toComplex hu, hc⟩

/-- The additive Cousin problem for two open sets that cover a pseudoconvex set. -/
theorem IsPseudoconvex.exists_split [FiniteDimensional ℂ E] {Ω U V : Set E}
    (h : IsPseudoconvex Ω) (hU : IsOpen U) (hV : IsOpen V) (hUΩ : U ⊆ Ω) (hVΩ : V ⊆ Ω)
    (hcov : Ω ⊆ U ∪ V) {q : E → ℂ} (hq : DifferentiableOn ℂ q (U ∩ V)) :
    ∃ g₁ g₂ : E → ℂ, DifferentiableOn ℂ g₁ U ∧ DifferentiableOn ℂ g₂ V ∧
      ∀ z ∈ U ∩ V, g₂ z - g₁ z = q z := by
  let e : E ≃L[ℂ] (Fin (finrank ℂ E) → ℂ) := (finBasis ℂ E).equivFun.toContinuousLinearEquiv
  have hΩ : Complex.IsPseudoconvex (e.symm ⁻¹' Ω) := by
    have := (Complex.isPseudoconvex_image_continuousLinearEquiv e).mpr h.toComplex
    rwa [ContinuousLinearEquiv.image_eq_preimage_symm] at this
  let W : Bool → Set (Fin (finrank ℂ E) → ℂ) := fun b => e.symm ⁻¹' (bif b then V else U)
  let g : Bool → Bool → (Fin (finrank ℂ E) → ℂ) → ℂ := fun a b w =>
    (if b then q (e.symm w) else 0) - (if a then q (e.symm w) else 0)
  have hq' : DifferentiableOn ℂ (fun w => q (e.symm w)) (e.symm ⁻¹' (U ∩ V)) :=
    hq.comp e.symm.differentiable.differentiableOn (fun _ hw => hw)
  have hg : Complex.IsAdditiveCousinCocycle W g := by
    refine ⟨?_, ?_⟩
    · intro a b
      cases a <;> cases b
      · simp [g]
      · simpa [g, W, preimage_inter] using hq'
      · simpa [g, W, preimage_inter, inter_comm] using hq'
      · simp [g]
    · intro a b c z _
      simp only [g]
      ring
  obtain ⟨k, hk, hkg⟩ := hg.exists_differentiableOn_sub_eq_of_isPseudoconvex hΩ
    (by
      intro b
      cases b
      · exact hU.preimage e.symm.continuous
      · exact hV.preimage e.symm.continuous)
    (by
      intro b
      cases b
      · exact preimage_mono hUΩ
      · exact preimage_mono hVΩ)
    (by
      intro w hw
      rcases hcov hw with hw | hw
      · exact mem_iUnion.mpr ⟨false, hw⟩
      · exact mem_iUnion.mpr ⟨true, hw⟩)
  refine ⟨fun z => k false (e z), fun z => k true (e z), ?_, ?_, ?_⟩
  · exact (hk false).comp e.differentiable.differentiableOn (fun z hz => by simpa [W] using hz)
  · exact (hk true).comp e.differentiable.differentiableOn (fun z hz => by simpa [W] using hz)
  · intro z hz
    have := hkg false true (e z) (by simpa [W] using hz)
    simpa [g] using this

end Transport

/-! ## Division -/

section Division

/-- One step of the induction: division on the hyperplane section through the
missed point gives division on the whole pseudoconvex set. -/
theorem HasDivisionAt.of_hyperplane {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {Ω : Set E} {y : E} (hΩ : IsPseudoconvex Ω) (J : K →L[ℂ] E) (P : E →L[ℂ] K) (l : E →L[ℂ] ℂ)
    (hJP : ∀ v, l v = 0 → J (P v) = v)
    (h : HasDivisionAt {w : K | y + J w ∈ Ω} 0) : HasDivisionAt Ω y := by
  classical
  obtain ⟨m, L, a, ha, hid⟩ := h
  have ho := hΩ.isOpen
  have hPc : Continuous fun z => P (z - y) := P.continuous.comp (continuous_id.sub continuous_const)
  have hlc : Continuous fun z => l (z - y) := l.continuous.comp (continuous_id.sub continuous_const)
  have hPd : Differentiable ℂ fun z => P (z - y) :=
    P.differentiable.comp (differentiable_id.sub (differentiable_const y))
  have hld : Differentiable ℂ fun z => l (z - y) :=
    l.differentiable.comp (differentiable_id.sub (differentiable_const y))
  let W : Set E := Ω ∩ {z | y + J (P (z - y)) ∈ Ω}
  let V : Set E := Ω ∩ {z | l (z - y) ≠ 0}
  have hW : IsOpen W := ho.inter (ho.preimage (continuous_const.add (J.continuous.comp hPc)))
  have hV : IsOpen V := ho.inter (isOpen_ne.preimage hlc)
  have hker : ∀ z ∈ Ω, l (z - y) = 0 → z ∈ W := by
    intro z hz hl
    refine ⟨hz, ?_⟩
    change y + J (P (z - y)) ∈ Ω
    rw [hJP _ hl]
    simpa using hz
  have hcov : Ω ⊆ W ∪ V := by
    intro z hz
    by_cases hl : l (z - y) = 0
    · exact Or.inl (hker z hz hl)
    · exact Or.inr ⟨hz, hl⟩
  have haP : ∀ j, DifferentiableOn ℂ (fun z => a j (P (z - y))) W := fun j =>
    (ha j).comp hPd.differentiableOn (fun _ hz => And.right hz)
  have hidP : ∀ z ∈ W, ∑ j, L j (P (z - y)) * a j (P (z - y)) = 1 := by
    intro z hz
    simpa using hid (P (z - y)) hz.2
  have hinv : DifferentiableOn ℂ (fun z => (l (z - y))⁻¹) V :=
    hld.differentiableOn.fun_inv (fun _ hz => hz.2)
  have hquot : ∀ j, DifferentiableOn ℂ (fun z => a j (P (z - y)) / l (z - y)) (W ∩ V) := by
    intro j
    simp only [div_eq_mul_inv]
    exact ((haP j).mono inter_subset_left).fun_mul (hinv.mono inter_subset_right)
  choose g₁ g₂ hg₁ hg₂ hg using fun j => hΩ.exists_split hW hV inter_subset_left
    inter_subset_left hcov (hquot j)
  -- the extended coefficients
  let A : Fin m → E → ℂ := fun j z =>
    if l (z - y) = 0 then a j (P (z - y)) else l (z - y) * g₂ j z
  have hAV : ∀ j, ∀ z ∈ V, A j z = l (z - y) * g₂ j z := fun j z hz => ite_eq_right hz.2
  have hAW : ∀ j, ∀ z ∈ W, A j z = l (z - y) * g₁ j z + a j (P (z - y)) := by
    intro j z hz
    by_cases hl : l (z - y) = 0
    · simp only [A, ite_eq_left hl]
      rw [hl, zero_mul, zero_add]
    · have h2 := hg j z ⟨hz, hz.1, hl⟩
      rw [hAV j z ⟨hz.1, hl⟩, eq_add_of_sub_eq h2]
      field_simp
      ring
  have glue : ∀ f f₁ f₂ : E → ℂ, DifferentiableOn ℂ f₁ W → DifferentiableOn ℂ f₂ V →
      EqOn f f₁ W → EqOn f f₂ V → DifferentiableOn ℂ f Ω := by
    intro f f₁ f₂ h₁ h₂ he₁ he₂ z hz
    rcases hcov hz with hz | hz
    · exact ((h₁.congr he₁).differentiableAt (hW.mem_nhds hz)).differentiableWithinAt
    · exact ((h₂.congr he₂).differentiableAt (hV.mem_nhds hz)).differentiableWithinAt
  have hA : ∀ j, DifferentiableOn ℂ (A j) Ω := fun j =>
    glue _ _ _ ((hld.differentiableOn.mul (hg₁ j)).add (haP j))
      (hld.differentiableOn.mul (hg₂ j)) (hAW j) (hAV j)
  -- the coefficient of the normal form
  let B : E → ℂ := fun z => if l (z - y) = 0 then -∑ j, L j (P (z - y)) * g₁ j z
    else (1 - ∑ j, L j (P (z - y)) * A j z) / l (z - y)
  have hLP : ∀ j, Differentiable ℂ fun z => L j (P (z - y)) := fun j =>
    (L j).differentiable.comp hPd
  have hBV : ∀ z ∈ V, B z = (1 - ∑ j, L j (P (z - y)) * A j z) / l (z - y) :=
    fun z hz => ite_eq_right hz.2
  have hBW : ∀ z ∈ W, B z = -∑ j, L j (P (z - y)) * g₁ j z := by
    intro z hz
    by_cases hl : l (z - y) = 0
    · exact ite_eq_left hl
    · have hs : ∑ j, L j (P (z - y)) * A j z =
          l (z - y) * ∑ j, L j (P (z - y)) * g₁ j z + 1 := by
        rw [← hidP z hz, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hAW j z hz]
        ring
      rw [hBV z ⟨hz.1, hl⟩, hs]
      field_simp
      ring
  have hB : DifferentiableOn ℂ B Ω := by
    refine glue _ _ _ ?_ ?_ hBW hBV
    · exact (DifferentiableOn.fun_sum fun j _ =>
        (hLP j).differentiableOn.mul (hg₁ j)).neg
    · simp only [div_eq_mul_inv]
      exact ((differentiableOn_const 1).sub (DifferentiableOn.fun_sum fun j _ =>
        (hLP j).differentiableOn.mul ((hA j).mono inter_subset_left))).fun_mul hinv
  refine ⟨m + 1, Fin.cons l fun j => (L j).comp P, Fin.cons B A, ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using hB
    · simpa using hA j
  · intro z hz
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ContinuousLinearMap.comp_apply]
    by_cases hl : l (z - y) = 0
    · have hzW := hker z hz hl
      rw [hl, zero_mul, zero_add, ← hidP z hzW]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hAW j z hzW, hl, zero_mul, zero_add]
    · rw [hBV z ⟨hz, hl⟩, mul_div_cancel₀ _ hl]
      ring

/-- The division property in the proof of Lemma 6.4. Neither connectedness nor
boundedness is needed. -/
theorem IsPseudoconvex.hasDivisionAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {Ω : Set E} (hΩ : IsPseudoconvex Ω) {y : E} (hy : y ∉ Ω) :
    HasDivisionAt Ω y := by
  induction hn : finrank ℂ E generalizing E with
  | zero =>
    have : Subsingleton E := finrank_zero_iff.mp hn
    refine ⟨0, fun _ => 0, fun _ _ => 0, fun j => j.elim0, ?_⟩
    intro z hz
    exact (hy (Subsingleton.elim z y ▸ hz)).elim
  | succ n ih =>
    have : Nontrivial E := finrank_pos_iff.mp (by omega : 0 < finrank ℂ E)
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    let K : Submodule ℂ E := (ℂ ∙ v)ᗮ
    have hK : finrank ℂ K = n := by
      have := (ℂ ∙ v).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton hv, hn] at this
      change finrank ℂ (ℂ ∙ v)ᗮ = n
      omega
    refine HasDivisionAt.of_hyperplane hΩ K.subtypeL K.orthogonalProjectionOnto (innerSL ℂ v) ?_ ?_
    · intro w hw
      have hwK : w ∈ K := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by simpa using hw)
      exact Submodule.starProjection_eq_self_iff.mpr hwK
    · exact ih (hΩ.section y K.subtypeₗᵢ) (by simpa [sectionMap] using hy) hK

end Division

end KahlerExtension
