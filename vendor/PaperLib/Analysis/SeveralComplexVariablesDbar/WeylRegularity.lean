-- Modified copy of PaperLib/Analysis/SeveralComplexVariablesDbar/WeylRegularity.lean from
-- https://github.com/google-deepmind/formal-papers at commit 147a587fa6107c25dde3dc9ec88d9af9872530c8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompactSupport

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Analysis.Complex.Wirtinger.LeviForm
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Multivariate Distributional `∂̄` Regularity and Exponentially Weighted Measures

Distributional `(0, 1)` Cauchy--Riemann equations (`Complex.HasWeakDelBarOn`), distributional
`∂̄`-closedness (`Complex.IsWeakDelBarClosedOn`), exponentially weighted measures
(`Complex.expWeightMeasure`), and the multivariate distributional Weyl regularity theorem for `∂̄`
on open subsets `Ω ⊆ ι → ℂ` with respect to any additive Haar measure `μ`.

## Main declarations

* `Complex.HasWeakDelBarOn`: distributional `∂̄u = f` on `Ω ⊆ ι → ℂ` with linearity, congruence,
  almost-everywhere uniqueness, classical consistency, and witnesses on `Fin 2 → ℂ`.
* `Complex.IsWeakDelBarClosedOn`: distributional `∂̄`-closedness on `Ω` with classical `C¹` bridge,
  distributional exactness, `C¹` test upgrade, and witnesses on `Fin 2 → ℂ`.
* `Complex.expWeightMeasure`: exponentially weighted measure `dμ_φ(z) = e^{-φ(z)} dμ(z)`.
* `Complex.hasWeakDelBarOn_zero_iff_exists_differentiableOn_ae_eq`,
  `Complex.hasWeakDelBarOn_zero_iff_differentiableOn_of_continuousOn`: multivariate distributional
  Weyl regularity for `∂̄`.
-/

@[expose] public section

open ComplexConjugate ContinuousLinearMap Filter Function InnerProductSpace Laplacian MeasureTheory
  Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology

namespace Complex

section PrivateHelpers

section NormedHelpers
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

private lemma continuous_conjWirtingerDeriv_apply_of_contDiff {ψ : V → W} {n : WithTop ℕ∞}
    (hψ : ContDiff ℝ n ψ) (hn : 1 ≤ n) (v : V) :
    Continuous fun z ↦ TauCeti.conjWirtingerDeriv ψ z v := by
  have hdf := (hψ.of_le hn).continuous_fderiv one_ne_zero
  simp only [TauCeti.conjWirtingerDeriv_apply]
  exact ((hdf.clm_apply continuous_const).add
    ((hdf.clm_apply continuous_const).const_smul I)).const_smul (2 : ℂ)⁻¹

private lemma tsupport_conjWirtingerDeriv_apply_subset (ψ : V → W) (v : V) :
    tsupport (fun z ↦ TauCeti.conjWirtingerDeriv ψ z v) ⊆ tsupport ψ :=
  closure_minimal (fun z hz ↦ by_contra fun h ↦ hz <| by
    change TauCeti.conjWirtingerDeriv ψ z v = 0
    rw [(notMem_tsupport_iff_eventuallyEq.mp h).conjWirtingerDeriv_eq, Pi.zero_def,
      (differentiableAt_const (0 : W)).conjWirtingerDeriv_eq_zero, zero_apply])
    (isClosed_tsupport ψ)

private lemma hasCompactSupport_conjWirtingerDeriv_apply {ψ : V → W} (hψc : HasCompactSupport ψ)
    (v : V) : HasCompactSupport fun z ↦ TauCeti.conjWirtingerDeriv ψ z v :=
  hψc.of_isClosed_subset (isClosed_tsupport _) (tsupport_conjWirtingerDeriv_apply_subset ψ v)

end NormedHelpers

private lemma integrable_mul_of_locallyIntegrableOn_of_tsupport_subset {X : Type*}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {Ω : Set X}
    {g η : X → ℂ} (hg : LocallyIntegrableOn g Ω μ) (hη : Continuous η) (hηc : HasCompactSupport η)
    (hηΩ : tsupport η ⊆ Ω) : Integrable (fun z ↦ g z * η z) μ := by
  have hint := (hg.integrableOn_compact_subset hηΩ hηc.isCompact).mul_continuousOn hη.continuousOn
    hηc.isCompact
  have heq : (fun z ↦ g z * η z) = (tsupport η).indicator (fun z ↦ g z * η z) := by
    ext z; by_cases hz : z ∈ tsupport η
    · exact (indicator_of_mem hz (fun y ↦ g y * η y)).symm
    · rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz, mul_zero]
  rwa [heq, integrable_indicator_iff (isClosed_tsupport η).measurableSet]

private lemma integrable_mul_conjWirtingerDeriv_of_locallyIntegrableOn {ι : Type*} [Fintype ι]
    [MeasurableSpace (ι → ℂ)] [OpensMeasurableSpace (ι → ℂ)] {μ : Measure (ι → ℂ)}
    {Ω : Set (ι → ℂ)} {g ψ : (ι → ℂ) → ℂ} (hg : LocallyIntegrableOn g Ω μ) {n : WithTop ℕ∞}
    (hψ : ContDiff ℝ n ψ) (hn : 1 ≤ n) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (v : ι → ℂ) : Integrable (fun z ↦ g z * TauCeti.conjWirtingerDeriv ψ z v) μ :=
  integrable_mul_of_locallyIntegrableOn_of_tsupport_subset hg
    (continuous_conjWirtingerDeriv_apply_of_contDiff hψ hn v)
    (hasCompactSupport_conjWirtingerDeriv_apply hψc v)
    ((tsupport_conjWirtingerDeriv_apply_subset ψ v).trans hψΩ)

private lemma integral_mul_conjWirtingerDeriv_eq_neg_of_contDiffOn {ι : Type*} [Fintype ι]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) {u ψ : (ι → ℂ) → ℂ} (hu : ContDiffOn ℝ 1 u Ω)
    {n : WithTop ℕ∞} (hψ : ContDiff ℝ n ψ) (hn : 1 ≤ n) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Ω) (v : ι → ℂ) :
    ∫ z, u z * TauCeti.conjWirtingerDeriv ψ z v ∂μ =
      -∫ z, TauCeti.conjWirtingerDeriv u z v * ψ z ∂μ := by
  classical
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le hn
  let w : (ι → ℂ) → ℂ := fun z ↦ if z ∈ Ω then u z * ψ z else 0
  have hw_eq_Ω : EqOn w (fun z ↦ u z * ψ z) Ω := fun z hz ↦ by simp [w, hz]
  have hw_c1 : ContDiff ℝ 1 w := contDiff_iff_contDiffAt.2 fun z ↦ by
    by_cases hz : z ∈ Ω
    · exact ((hu.contDiffAt (hΩ.mem_nhds hz)).mul hψ1.contDiffAt).congr_of_eventuallyEq
        (hw_eq_Ω.eventuallyEq_of_mem (hΩ.mem_nhds hz))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hz (hψΩ hm)] with y hy
      by_cases hyΩ : y ∈ Ω <;> simp [w, hyΩ, hy]
  have hwc : HasCompactSupport w := hψc.mono fun z hz hψ0 ↦
    hz (by simp only [w, mem_support] at hz; split_ifs at hz <;> simp_all)
  have hpt : ∀ z, TauCeti.conjWirtingerDeriv w z v =
      u z * TauCeti.conjWirtingerDeriv ψ z v + TauCeti.conjWirtingerDeriv u z v * ψ z := fun z ↦ by
    by_cases hz : z ∈ tsupport ψ
    · have hev : w =ᶠ[𝓝 z] fun y ↦ u y * ψ y := hw_eq_Ω.eventuallyEq_of_mem (hΩ.mem_nhds (hψΩ hz))
      have huz := (hu.differentiableOn one_ne_zero z (hψΩ hz)).differentiableAt
        (hΩ.mem_nhds (hψΩ hz))
      rw [hev.conjWirtingerDeriv_eq, TauCeti.conjWirtingerDeriv_fun_mul huz
        (hψ1.differentiable one_ne_zero z), add_apply, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, mul_comm (ψ z)]
    · have hψ0 : ψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
      have hw0 : w =ᶠ[𝓝 z] 0 := hψ0.mono fun y hy ↦ by by_cases hyΩ : y ∈ Ω <;> simp [w, hyΩ, hy]
      rw [hw0.conjWirtingerDeriv_eq, hψ0.conjWirtingerDeriv_eq, hψ0.self_of_nhds, Pi.zero_def,
        (differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero]; simp
  have hdu_loc : LocallyIntegrableOn (fun z ↦ TauCeti.conjWirtingerDeriv u z v) Ω μ :=
    ((hu.conjWirtingerDeriv_apply_of_isOpen hΩ (m := 0) (by norm_num) v).continuousOn
      ).locallyIntegrableOn hΩ.measurableSet
  have hint1 : Integrable (fun z ↦ u z * TauCeti.conjWirtingerDeriv ψ z v) μ :=
    integrable_mul_conjWirtingerDeriv_of_locallyIntegrableOn
      (hu.continuousOn.locallyIntegrableOn hΩ.measurableSet) hψ hn hψc hψΩ v
  have hint2 : Integrable (fun z ↦ TauCeti.conjWirtingerDeriv u z v * ψ z) μ :=
    integrable_mul_of_locallyIntegrableOn_of_tsupport_subset hdu_loc hψ1.continuous hψc hψΩ
  have hzero := integral_conjWirtingerDeriv_apply_eq_zero_of_hasCompactSupport (μ := μ) hw_c1 hwc v
  simp_rw [hpt] at hzero; rw [integral_add hint1 hint2] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

private lemma congr_ae_conjWirtingerDeriv_integral {ι : Type*} [Fintype ι] [MeasurableSpace (ι → ℂ)]
    [OpensMeasurableSpace (ι → ℂ)] {μ : Measure (ι → ℂ)} {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    {g₁ g₂ ψ : (ι → ℂ) → ℂ} (hg : g₁ =ᵐ[μ.restrict Ω] g₂) (hψΩ : tsupport ψ ⊆ Ω) (v : ι → ℂ) :
    ∫ z, g₁ z * TauCeti.conjWirtingerDeriv ψ z v ∂μ =
      ∫ z, g₂ z * TauCeti.conjWirtingerDeriv ψ z v ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp hg] with z hz
  by_cases hzΩ : z ∈ Ω
  · rw [hz hzΩ]
  · have hzψ : z ∉ tsupport ψ := fun hm ↦ hzΩ (hψΩ hm)
    rw [(notMem_tsupport_iff_eventuallyEq.mp hzψ).conjWirtingerDeriv_eq, Pi.zero_def,
      (differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero, zero_apply, mul_zero, mul_zero]

section DensityRestrictHelpers
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} {U : Set E} {φ : E → ℝ} {c : ℝ≥0∞}

end DensityRestrictHelpers

end PrivateHelpers

section HasWeakDelBarOn

/-- Distributional `(0, 1)` Cauchy--Riemann equation `∂̄u = f` on `Ω ⊆ ι → ℂ` relative to `μ`. -/
def HasWeakDelBarOn {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → ℂ)]
    (μ : Measure (ι → ℂ)) (Ω : Set (ι → ℂ)) (u : (ι → ℂ) → ℂ) (f : ι → (ι → ℂ) → ℂ) : Prop :=
  LocallyIntegrableOn u Ω μ ∧ (∀ j, LocallyIntegrableOn (f j) Ω μ) ∧
    ∀ ψ : (ι → ℂ) → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∀ j : ι, ∫ z, u z * TauCeti.conjWirtingerDeriv ψ z (Pi.single j 1) ∂μ =
        -∫ z, f j z * ψ z ∂μ

section BasicAPI
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → ℂ)] {μ : Measure (ι → ℂ)}
  {Ω Ω' : Set (ι → ℂ)} {u u₁ u₂ : (ι → ℂ) → ℂ} {f f₁ f₂ : ι → (ι → ℂ) → ℂ}

/-- A distributional `∂̄`-solution on `Ω` is locally integrable on `Ω`. -/
theorem HasWeakDelBarOn.locallyIntegrableOn (h : HasWeakDelBarOn μ Ω u f) :
    LocallyIntegrableOn u Ω μ := h.1

/-- Each component `f j` of a distributional `∂̄`-derivative on `Ω` is locally integrable on `Ω`. -/
theorem HasWeakDelBarOn.locallyIntegrableOn_deriv (h : HasWeakDelBarOn μ Ω u f) (j : ι) :
    LocallyIntegrableOn (f j) Ω μ := h.2.1 j

/-- Defining integration-by-parts identity of `Complex.HasWeakDelBarOn`. -/
theorem HasWeakDelBarOn.integral_mul_conjWirtingerDeriv_eq_neg (h : HasWeakDelBarOn μ Ω u f)
    {ψ : (ι → ℂ) → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (j : ι) : ∫ z, u z * TauCeti.conjWirtingerDeriv ψ z (Pi.single j 1) ∂μ = -∫ z, f j z * ψ z ∂μ :=
  h.2.2 ψ hψ hψc hψΩ j

/-- The zero function has distributional `∂̄`-derivative `0` on every set `Ω` and for every `μ`. -/
theorem hasWeakDelBarOn_zero (μ : Measure (ι → ℂ)) (Ω : Set (ι → ℂ)) :
    HasWeakDelBarOn μ Ω (0 : (ι → ℂ) → ℂ) 0 :=
  ⟨locallyIntegrableOn_zero, fun _ ↦ locallyIntegrableOn_zero, fun _ _ _ _ _ ↦ by simp⟩

/-- Monotonicity of `Complex.HasWeakDelBarOn` under domain inclusion `Ω' ⊆ Ω`. -/
theorem HasWeakDelBarOn.mono (h : HasWeakDelBarOn μ Ω u f) (hsub : Ω' ⊆ Ω) :
    HasWeakDelBarOn μ Ω' u f :=
  ⟨h.1.mono_set hsub, fun j ↦ (h.2.1 j).mono_set hsub,
    fun ψ hψ hψc hψΩ' ↦ h.2.2 ψ hψ hψc (hψΩ'.trans hsub)⟩

/-- Negation commutes with `Complex.HasWeakDelBarOn`. -/
theorem HasWeakDelBarOn.neg (h : HasWeakDelBarOn μ Ω u f) : HasWeakDelBarOn μ Ω (-u) (-f) :=
  ⟨h.1.neg, fun j ↦ (h.2.1 j).neg, fun ψ hψ hψc hψΩ j ↦ by
    simp only [Pi.neg_apply, neg_mul, integral_neg, h.2.2 ψ hψ hψc hψΩ j]⟩

/-- Pointwise multiplication by a complex constant commutes with `Complex.HasWeakDelBarOn`. -/
theorem HasWeakDelBarOn.const_mul (h : HasWeakDelBarOn μ Ω u f) (c : ℂ) :
    HasWeakDelBarOn μ Ω (fun z ↦ c * u z) (fun j z ↦ c * f j z) :=
  ⟨h.1.smul c, fun j ↦ (h.2.1 j).smul c, fun ψ hψ hψc hψΩ j ↦ by
    simp_rw [mul_assoc, integral_const_mul, h.2.2 ψ hψ hψc hψΩ j, mul_neg]⟩

/-- Complex scalar multiplication commutes with `Complex.HasWeakDelBarOn`. -/
theorem HasWeakDelBarOn.const_smul (h : HasWeakDelBarOn μ Ω u f) (c : ℂ) :
    HasWeakDelBarOn μ Ω (c • u) (c • f) := h.const_mul c

section OpensMeasurable
variable [OpensMeasurableSpace (ι → ℂ)]

/-- Almost-everywhere replacement of `u` on open `Ω` preserves `Complex.HasWeakDelBarOn`. -/
theorem HasWeakDelBarOn.congr_ae {u' : (ι → ℂ) → ℂ} (h : HasWeakDelBarOn μ Ω u f)
    (hΩ : IsOpen Ω) (hu : u =ᵐ[μ.restrict Ω] u') : HasWeakDelBarOn μ Ω u' f :=
  ⟨h.locallyIntegrableOn.congr hu, h.locallyIntegrableOn_deriv, fun _ hψ hψc hψΩ j ↦
    (congr_ae_conjWirtingerDeriv_integral hΩ hu.symm hψΩ _).trans
      (h.integral_mul_conjWirtingerDeriv_eq_neg hψ hψc hψΩ j)⟩

/-- Almost-everywhere replacement of each `f j` on open `Ω` preserves `Complex.HasWeakDelBarOn`. -/
theorem HasWeakDelBarOn.congr_ae_deriv {f' : ι → (ι → ℂ) → ℂ} (h : HasWeakDelBarOn μ Ω u f)
    (hΩ : IsOpen Ω) (hf : ∀ j, f j =ᵐ[μ.restrict Ω] f' j) : HasWeakDelBarOn μ Ω u f' := by
  refine ⟨h.locallyIntegrableOn, fun j ↦ (h.locallyIntegrableOn_deriv j).congr (hf j),
    fun ψ hψ hψc hψΩ j ↦ ?_⟩
  rw [h.integral_mul_conjWirtingerDeriv_eq_neg hψ hψc hψΩ j]; congr 1; refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp (hf j)] with z hz
  by_cases hzΩ : z ∈ Ω
  · rw [hz hzΩ]
  · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hzΩ (hψΩ hm), mul_zero, mul_zero]

/-- Addition commutes with `Complex.HasWeakDelBarOn`. -/
theorem HasWeakDelBarOn.add (h₁ : HasWeakDelBarOn μ Ω u₁ f₁) (h₂ : HasWeakDelBarOn μ Ω u₂ f₂) :
    HasWeakDelBarOn μ Ω (u₁ + u₂) (f₁ + f₂) := by
  refine ⟨h₁.1.add h₂.1, fun j ↦ (h₁.2.1 j).add (h₂.2.1 j), fun ψ hψ hψc hψΩ j ↦ ?_⟩
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (integrable_mul_conjWirtingerDeriv_of_locallyIntegrableOn h₁.1 hψ (by simp)
        hψc hψΩ _) (integrable_mul_conjWirtingerDeriv_of_locallyIntegrableOn h₂.1 hψ (by simp)
        hψc hψΩ _),
    integral_add (integrable_mul_of_locallyIntegrableOn_of_tsupport_subset (h₁.2.1 j)
        hψ.continuous hψc hψΩ) (integrable_mul_of_locallyIntegrableOn_of_tsupport_subset (h₂.2.1 j)
        hψ.continuous hψc hψΩ),
    h₁.2.2 ψ hψ hψc hψΩ j, h₂.2.2 ψ hψ hψc hψΩ j, neg_add]

/-- Subtraction commutes with `Complex.HasWeakDelBarOn`. -/
theorem HasWeakDelBarOn.sub (h₁ : HasWeakDelBarOn μ Ω u₁ f₁) (h₂ : HasWeakDelBarOn μ Ω u₂ f₂) :
    HasWeakDelBarOn μ Ω (u₁ - u₂) (f₁ - f₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

end OpensMeasurable

section BorelAndHaar
variable [BorelSpace (ι → ℂ)]

/-- **Almost-everywhere uniqueness of distributional `∂̄`-derivatives** on open `Ω`. -/
theorem HasWeakDelBarOn.ae_eq (h₁ : HasWeakDelBarOn μ Ω u f₁) (h₂ : HasWeakDelBarOn μ Ω u f₂)
    (hΩ : IsOpen Ω) (j : ι) : f₁ j =ᵐ[μ.restrict Ω] f₂ j := by
  have key : ∀ φ : (ι → ℂ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ z, φ z • (f₁ j - f₂ j) z ∂μ = 0 := fun φ hφ hφc hφΩ ↦ by
    let ψ : (ι → ℂ) → ℂ := fun z ↦ (φ z : ℂ)
    have hψ : ContDiff ℝ ∞ ψ := ofRealCLM.contDiff.comp hφ
    have hψc : HasCompactSupport ψ := hφc.comp_left ofReal_zero
    have hψΩ : tsupport ψ ⊆ Ω := (tsupport_comp_subset ofReal_zero φ).trans hφΩ
    have heq := neg_injective <| (h₁.integral_mul_conjWirtingerDeriv_eq_neg hψ hψc hψΩ j
      ).symm.trans (h₂.integral_mul_conjWirtingerDeriv_eq_neg hψ hψc hψΩ j)
    have hsmul : ∀ g : (ι → ℂ) → ℂ, ∀ z, φ z • g z = g z * ψ z := fun g z ↦ by
      simp [ψ, Complex.real_smul, mul_comm]
    simp only [Pi.sub_apply, smul_sub, hsmul]
    rw [integral_sub
        (integrable_mul_of_locallyIntegrableOn_of_tsupport_subset (h₁.locallyIntegrableOn_deriv j)
          hψ.continuous hψc hψΩ)
        (integrable_mul_of_locallyIntegrableOn_of_tsupport_subset (h₂.locallyIntegrableOn_deriv j)
          hψ.continuous hψc hψΩ),
      heq, sub_self]
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((h₁.locallyIntegrableOn_deriv j).sub (h₂.locallyIntegrableOn_deriv j)) key
  rw [EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
  filter_upwards [hz] with z hz hzΩ; simpa only [Pi.sub_apply, sub_eq_zero] using hz hzΩ

variable [μ.IsAddHaarMeasure]

/-- **Classical consistency for `C¹` maps** on open `Ω`. -/
theorem hasWeakDelBarOn_of_contDiffOn (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω) :
    HasWeakDelBarOn μ Ω u (fun j z ↦ TauCeti.conjWirtingerDeriv u z (Pi.single j 1)) :=
  ⟨hu.continuousOn.locallyIntegrableOn hΩ.measurableSet, fun j ↦
    ((hu.conjWirtingerDeriv_apply_of_isOpen hΩ (m := 0) (by norm_num) (Pi.single j 1)
      ).continuousOn).locallyIntegrableOn hΩ.measurableSet,
    fun _ hψ hψc hψΩ j ↦ integral_mul_conjWirtingerDeriv_eq_neg_of_contDiffOn hΩ hu hψ (by simp)
      hψc hψΩ (Pi.single j 1)⟩

/-- Every function complex differentiable on open `Ω` satisfies `HasWeakDelBarOn μ Ω u 0`. -/
theorem _root_.DifferentiableOn.hasWeakDelBarOn_zero (hΩ : IsOpen Ω) (hu : DifferentiableOn ℂ u Ω) :
    HasWeakDelBarOn μ Ω u 0 := by
  have hu_c1 := (hu.contDiffOn_of_finiteDimensional (n := 1) hΩ).restrict_scalars ℝ
  refine (hasWeakDelBarOn_of_contDiffOn (μ := μ) hΩ hu_c1).congr_ae_deriv hΩ fun j ↦ ?_
  rw [EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
  exact ae_of_all _ fun z hz ↦ by
    simp [(hu z hz).differentiableAt (hΩ.mem_nhds hz) |>.conjWirtingerDeriv_eq_zero]

end BorelAndHaar
end BasicAPI

end HasWeakDelBarOn

section IsWeakDelBarClosedOn

/-- Distributional `∂̄`-closedness of `f : ι → (ι → ℂ) → ℂ` on `Ω ⊆ ι → ℂ` relative to `μ`. -/
def IsWeakDelBarClosedOn {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → ℂ)]
    (μ : Measure (ι → ℂ)) (Ω : Set (ι → ℂ)) (f : ι → (ι → ℂ) → ℂ) : Prop :=
  (∀ j, LocallyIntegrableOn (f j) Ω μ) ∧
    ∀ ψ : (ι → ℂ) → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω → ∀ j k : ι,
      ∫ z, f k z * TauCeti.conjWirtingerDeriv ψ z (Pi.single j 1) ∂μ =
        ∫ z, f j z * TauCeti.conjWirtingerDeriv ψ z (Pi.single k 1) ∂μ

/-- Characterization of `Complex.IsWeakDelBarClosedOn` via local integrability and symmetric
test-function pairings. -/
@[simp, grind =]
theorem isWeakDelBarClosedOn_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → ℂ)]
    {μ : Measure (ι → ℂ)} {Ω : Set (ι → ℂ)} {f : ι → (ι → ℂ) → ℂ} :
    IsWeakDelBarClosedOn μ Ω f ↔ (∀ j, LocallyIntegrableOn (f j) Ω μ) ∧
      ∀ ψ : (ι → ℂ) → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω → ∀ j k : ι,
        ∫ z, f k z * TauCeti.conjWirtingerDeriv ψ z (Pi.single j 1) ∂μ =
          ∫ z, f j z * TauCeti.conjWirtingerDeriv ψ z (Pi.single k 1) ∂μ := Iff.rfl

section BasicAPI
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → ℂ)]
  {μ : Measure (ι → ℂ)} {Ω Ω' : Set (ι → ℂ)} {f f₁ f₂ : ι → (ι → ℂ) → ℂ}

/-- Each component of a distributionally `∂̄`-closed family on `Ω` is locally integrable on `Ω`. -/
theorem IsWeakDelBarClosedOn.locallyIntegrableOn (hf : IsWeakDelBarClosedOn μ Ω f) (j : ι) :
    LocallyIntegrableOn (f j) Ω μ := hf.1 j

/-- Symmetry of distributional `∂̄`-pairings for `Complex.IsWeakDelBarClosedOn`. -/
theorem IsWeakDelBarClosedOn.integral_mul_conjWirtingerDeriv_comm (hf : IsWeakDelBarClosedOn μ Ω f)
    {ψ : (ι → ℂ) → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (j k : ι) : ∫ z, f k z * TauCeti.conjWirtingerDeriv ψ z (Pi.single j 1) ∂μ =
      ∫ z, f j z * TauCeti.conjWirtingerDeriv ψ z (Pi.single k 1) ∂μ := hf.2 ψ hψ hψc hψΩ j k

/-- The identically zero `(0, 1)`-family is distributionally `∂̄`-closed on every set `Ω`. -/
theorem isWeakDelBarClosedOn_zero (μ : Measure (ι → ℂ)) (Ω : Set (ι → ℂ)) :
    IsWeakDelBarClosedOn μ Ω 0 :=
  ⟨fun _ ↦ locallyIntegrableOn_zero, fun _ _ _ _ _ _ ↦ by simp⟩

/-- Complex scalar multiplication preserves `Complex.IsWeakDelBarClosedOn`. -/
theorem IsWeakDelBarClosedOn.const_smul (hf : IsWeakDelBarClosedOn μ Ω f) (c : ℂ) :
    IsWeakDelBarClosedOn μ Ω (c • f) :=
  ⟨fun j ↦ (hf.1 j).smul c, fun ψ hψ hψc hψΩ j k ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, hf.2 ψ hψ hψc hψΩ j k]⟩

/-- **Distributional exactness (`∂̄² = 0`)** for `Complex.HasWeakDelBarOn`. -/
theorem HasWeakDelBarOn.isWeakDelBarClosedOn {u : (ι → ℂ) → ℂ} (hu : HasWeakDelBarOn μ Ω u f) :
    IsWeakDelBarClosedOn μ Ω f := by
  refine ⟨hu.locallyIntegrableOn_deriv, fun ψ hψ hψc hψΩ j k ↦ ?_⟩
  have hsub : ∀ m : ι,
      HasCompactSupport (fun z ↦ TauCeti.conjWirtingerDeriv ψ z (Pi.single m 1)) ∧
        tsupport (fun z ↦ TauCeti.conjWirtingerDeriv ψ z (Pi.single m 1)) ⊆ Ω ∧
        ContDiff ℝ ∞ (fun z ↦ TauCeti.conjWirtingerDeriv ψ z (Pi.single m 1)) := fun m ↦
    ⟨hasCompactSupport_conjWirtingerDeriv_apply hψc _,
      (tsupport_conjWirtingerDeriv_apply_subset ψ _).trans hψΩ,
      contDiff_iff_contDiffAt.2 fun _ ↦ hψ.contDiffAt.conjWirtingerDeriv_apply (by simp) _⟩
  have hk := hu.integral_mul_conjWirtingerDeriv_eq_neg (hsub j).2.2 (hsub j).1 (hsub j).2.1 k
  have hj := hu.integral_mul_conjWirtingerDeriv_eq_neg (hsub k).2.2 (hsub k).1 (hsub k).2.1 j
  apply neg_injective; rw [← hk, ← hj]
  exact integral_congr_ae (ae_of_all _ fun z ↦ congrArg (u z * ·)
    (TauCeti.conjWirtingerDeriv_conjWirtingerDeriv_comm (hψ.contDiffAt.of_le (by simp))
      (Pi.single j 1) (Pi.single k 1)))

section OpensMeasurable
variable [OpensMeasurableSpace (ι → ℂ)]

/-- Almost-everywhere replacement of each component on open `Ω` preserves `IsWeakDelBarClosedOn`. -/
theorem IsWeakDelBarClosedOn.congr_ae {f' : ι → (ι → ℂ) → ℂ} (hf : IsWeakDelBarClosedOn μ Ω f)
    (hΩ : IsOpen Ω) (heq : ∀ j, f j =ᵐ[μ.restrict Ω] f' j) : IsWeakDelBarClosedOn μ Ω f' :=
  ⟨fun j ↦ (hf.locallyIntegrableOn j).congr (heq j), fun _ hψ hψc hψΩ j k ↦
    (congr_ae_conjWirtingerDeriv_integral hΩ (heq k).symm hψΩ _).trans <|
      (hf.integral_mul_conjWirtingerDeriv_comm hψ hψc hψΩ j k).trans
        (congr_ae_conjWirtingerDeriv_integral hΩ (heq j) hψΩ _)⟩

/-- Addition preserves `Complex.IsWeakDelBarClosedOn`. -/
theorem IsWeakDelBarClosedOn.add (h₁ : IsWeakDelBarClosedOn μ Ω f₁)
    (h₂ : IsWeakDelBarClosedOn μ Ω f₂) : IsWeakDelBarClosedOn μ Ω (f₁ + f₂) := by
  refine ⟨fun j ↦ (h₁.1 j).add (h₂.1 j), fun ψ hψ hψc hψΩ j k ↦ ?_⟩
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (integrable_mul_conjWirtingerDeriv_of_locallyIntegrableOn (h₁.1 k) hψ (by simp)
        hψc hψΩ _) (integrable_mul_conjWirtingerDeriv_of_locallyIntegrableOn (h₂.1 k) hψ (by simp)
        hψc hψΩ _),
    integral_add (integrable_mul_conjWirtingerDeriv_of_locallyIntegrableOn (h₁.1 j) hψ (by simp)
        hψc hψΩ _) (integrable_mul_conjWirtingerDeriv_of_locallyIntegrableOn (h₂.1 j) hψ (by simp)
        hψc hψΩ _),
    h₁.2 ψ hψ hψc hψΩ j k, h₂.2 ψ hψ hψc hψΩ j k]

end OpensMeasurable

/-- **Classical bridge for `C¹` `∂̄`-closed `(0, 1)`-families** on open `Ω`. -/
theorem IsDelBarClosedOn.isWeakDelBarClosedOn [BorelSpace (ι → ℂ)] [μ.IsAddHaarMeasure]
    (hclosed : IsDelBarClosedOn f Ω) (hΩ : IsOpen Ω) (hf : ∀ j, ContDiffOn ℝ 1 (f j) Ω) :
    IsWeakDelBarClosedOn μ Ω f := by
  refine ⟨fun j ↦ (hf j).continuousOn.locallyIntegrableOn hΩ.measurableSet,
    fun ψ hψ hψc hψΩ j k ↦ ?_⟩
  rw [integral_mul_conjWirtingerDeriv_eq_neg_of_contDiffOn hΩ (hf k) hψ (by simp) hψc hψΩ _,
    integral_mul_conjWirtingerDeriv_eq_neg_of_contDiffOn hΩ (hf j) hψ (by simp) hψc hψΩ _]
  congr 1; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ tsupport ψ
  · change TauCeti.conjWirtingerDeriv (f k) z (Pi.single j 1) * ψ z =
      TauCeti.conjWirtingerDeriv (f j) z (Pi.single k 1) * ψ z
    rw [isDelBarClosedOn_iff.mp hclosed z (hψΩ hz) j k]
  · simp [image_eq_zero_of_notMem_tsupport hz]

end BasicAPI

end IsWeakDelBarClosedOn

section ExpWeightMeasure

section MeasurableWeight
variable {E F : Type*} [MeasurableSpace E]

/-- The **exponentially weighted measure** `dμ_φ(z) = e^{-φ(z)} dμ(z)` on `E`. -/
noncomputable def expWeightMeasure (μ : Measure E) (φ : E → ℝ) : Measure E :=
  μ.withDensity (fun z ↦ ENNReal.ofReal (Real.exp (-φ z)))

/-- Almost-everywhere equivalence under `Complex.expWeightMeasure μ φ` matches `μ` for measurable
weights `φ`. -/
theorem ae_expWeightMeasure_iff {μ : Measure E} {φ : E → ℝ} (hφ : Measurable φ) {P : E → Prop} :
    (∀ᵐ z ∂expWeightMeasure μ φ, P z) ↔ ∀ᵐ z ∂μ, P z := by
  have hd : Measurable fun z ↦ ENNReal.ofReal (Real.exp (-φ z)) := by fun_prop
  exact ⟨fun h ↦ (withDensity_absolutelyContinuous' hd.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))).ae_le h,
    fun h ↦ (withDensity_absolutelyContinuous μ _).ae_le h⟩

variable [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} {φ : E → ℝ}

/-- Characterization of Bochner integrability with respect to `Complex.expWeightMeasure μ φ`. -/
theorem integrable_expWeightMeasure_iff (hφ : Measurable φ) {g : E → F} :
    Integrable g (expWeightMeasure μ φ) ↔ Integrable (fun z ↦ Real.exp (-φ z) • g z) μ := by
  have hd : Measurable fun z ↦ ENNReal.ofReal (Real.exp (-φ z)) := by fun_prop
  rw [expWeightMeasure, integrable_withDensity_iff_integrable_smul' hd
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Bochner integral against `Complex.expWeightMeasure μ φ` for a measurable weight `φ`. -/
theorem integral_expWeightMeasure (hφ : Measurable φ) (g : E → F) :
    ∫ z, g z ∂expWeightMeasure μ φ = ∫ z, Real.exp (-φ z) • g z ∂μ := by
  have hd : Measurable fun z ↦ ENNReal.ofReal (Real.exp (-φ z)) := by fun_prop
  rw [expWeightMeasure, integral_withDensity_eq_integral_toReal_smul hd
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Characterization of `L²(expWeightMeasure μ φ)` membership via unweighted integrability. -/
theorem memLp_two_expWeightMeasure_iff (hφ : Measurable φ) {g : E → F} :
    MemLp g 2 (expWeightMeasure μ φ) ↔
      AEStronglyMeasurable g μ ∧ Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) μ := by
  let w : E → ℝ≥0 := fun z ↦ Real.toNNReal (Real.exp (-φ z))
  have hw_meas : Measurable w := continuous_real_toNNReal.measurable.comp
    (Real.continuous_exp.measurable.comp hφ.neg)
  have hasm : AEStronglyMeasurable g (expWeightMeasure μ φ) ↔ AEStronglyMeasurable g μ := by
    rw [expWeightMeasure, show (fun z ↦ ENNReal.ofReal (Real.exp (-φ z))) = fun z ↦ (w z : ℝ≥0∞)
      from rfl, aestronglyMeasurable_withDensity_iff hw_meas]
    refine ⟨fun h ↦ (hw_meas.coe_nnreal_real.inv.aestronglyMeasurable.smul h).congr
      (ae_of_all _ fun z ↦ ?_), fun h ↦ hw_meas.coe_nnreal_real.aestronglyMeasurable.smul h⟩
    change (w z : ℝ)⁻¹ • (w z : ℝ) • g z = g z
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, smul_smul, inv_mul_cancel₀ (Real.exp_ne_zero _),
      one_smul]
  by_cases hg : AEStronglyMeasurable g μ
  · rw [memLp_two_iff_integrable_sq_norm (hasm.mpr hg), integrable_expWeightMeasure_iff hφ]
    simp only [hg, true_and, smul_eq_mul]
    exact integrable_congr (ae_of_all _ fun _ ↦ mul_comm _ _)
  · exact ⟨fun h ↦ False.elim (hg (hasm.mp h.aestronglyMeasurable)), fun h ↦ False.elim (hg h.1)⟩

end MeasurableWeight

end ExpWeightMeasure

section WeylRegularity

private lemma laplacian_comp_complexToRealEuclidean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {η : EuclideanSpace ℝ (ι ⊕ ι) → ℝ} (hη : ContDiff ℝ 2 η) (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    (Δ η x : ℂ) = 4 * ∑ j : ι,
      TauCeti.conjWirtingerDeriv
        (fun z : ι → ℂ ↦ TauCeti.wirtingerDeriv
          (fun y : ι → ℂ ↦ (η (TauCeti.complexToRealEuclidean ι y) : ℂ)) z (Pi.single j 1))
        ((TauCeti.complexToRealEuclidean ι).symm x) (Pi.single j 1) := by
  let e := TauCeti.complexToRealEuclidean ι
  let f : (ι → ℂ) → ℝ := η ∘ e
  set z := e.symm x
  have hfx : ContDiffAt ℝ 2 f z := (hη.comp e.contDiff).contDiffAt
  have hex : e.toContinuousLinearMap z = x := e.apply_symm_apply x
  change (Δ η x : ℂ) = 4 * ∑ j : ι,
    TauCeti.conjWirtingerDeriv
      (fun w : ι → ℂ ↦ TauCeti.wirtingerDeriv (fun y : ι → ℂ ↦ (f y : ℂ)) w (Pi.single j 1))
      z (Pi.single j 1)
  simp_rw [fun j ↦ TauCeti.conjWirtingerDeriv_wirtingerDeriv_eq_leviForm hfx
      (Pi.single j 1) (Pi.single j 1),
    fun j ↦ TauCeti.leviForm_apply_self hfx (Pi.single j 1)]
  have hiter : ∀ v : ι → ℂ, TauCeti.hessianQuadraticForm f z v =
      iteratedFDeriv ℝ 2 η x ![e v, e v] := fun v ↦ by
    rw [TauCeti.hessianQuadraticForm_apply,
      ← show iteratedFDeriv ℝ 2 f z ![v, v] = fderiv ℝ (fderiv ℝ f) z v v by
        simp [iteratedFDeriv_two_apply]]
    have hcomp := e.toContinuousLinearMap.iteratedFDeriv_comp_right hη z (i := 2) le_rfl
    change iteratedFDeriv ℝ 2 (η ∘ ⇑e.toContinuousLinearMap) z ![v, v] = _
    rw [hcomp, hex, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1; funext m; fin_cases m <;> rfl
  let b := EuclideanSpace.basisFun (ι ⊕ ι) ℝ
  have hb_inl : ∀ j : ι, e (Pi.single j 1) = b (Sum.inl j) := fun j ↦ by
    ext (i | i) <;> by_cases h : i = j <;>
      simp [e, b, EuclideanSpace.basisFun_apply, Pi.single_apply, h]
  have hb_inr : ∀ j : ι, e (I • Pi.single j 1) = b (Sum.inr j) := fun j ↦ by
    ext (i | i) <;> by_cases h : i = j <;>
      simp [e, b, EuclideanSpace.basisFun_apply, Pi.single_apply, h]
  simp_rw [hiter, hb_inl, hb_inr]
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis η b) x, Fintype.sum_sum_type]
  push_cast; rw [← Finset.sum_add_distrib]; simp only [Finset.mul_sum]
  exact (Finset.sum_congr rfl fun _ _ ↦ by ring).symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
  {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure] {Ω : Set (ι → ℂ)}

/-- **Multivariate distributional Weyl regularity for `∂̄` (forward implication)**: any
distributional solution of `∂̄u = 0` on open `Ω` agrees `μ`-a.e. with a holomorphic map on `Ω`. -/
theorem HasWeakDelBarOn.exists_differentiableOn_ae_eq {u : (ι → ℂ) → ℂ}
    (h : HasWeakDelBarOn μ Ω u 0) (hΩ : IsOpen Ω) :
    ∃ v : (ι → ℂ) → ℂ, DifferentiableOn ℂ v Ω ∧ u =ᵐ[μ.restrict Ω] v := by
  let e := TauCeti.complexToRealEuclidean ι
  let hme := e.toHomeomorph.toMeasurableEquiv
  have hcoe : (hme : (ι → ℂ) → EuclideanSpace ℝ (ι ⊕ ι)) = e := by ext z; rfl
  let ΩE : Opens (EuclideanSpace ℝ (ι ⊕ ι)) := ⟨e.symm ⁻¹' Ω, hΩ.preimage e.symm.continuous⟩
  let ν : Measure (EuclideanSpace ℝ (ι ⊕ ι)) := μ.map e
  have hν_eq : ν = μ.map hme := by rw [hcoe]
  have hν_haar : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  let uE : EuclideanSpace ℝ (ι ⊕ ι) → ℂ := u ∘ e.symm
  have huE_loc : LocallyIntegrableOn uE ΩE ν := fun x hx ↦ by
    obtain ⟨t, ht_nhds, hut⟩ := h.locallyIntegrableOn (e.symm x) hx
    refine ⟨e.symm ⁻¹' t, e.symm.continuous.continuousWithinAt.preimage_mem_nhdsWithin'' ht_nhds
      rfl, hν_eq ▸ (integrableOn_map_equiv hme).mpr ?_⟩
    convert hut using 1 <;> (ext z; simp [uE, hcoe])
  have huE_harm : TauCeti.WeaklyHarmonicOn ν ΩE uE := by
    refine TauCeti.weaklyHarmonicOn_iff.mpr ⟨huE_loc, fun φ ↦ ?_⟩
    rw [hν_eq, integral_map_equiv hme (μ := μ)
      (fun x ↦ Δ (φ : EuclideanSpace ℝ (ι ⊕ ι) → ℝ) x • uE x)]
    have hφ_c2 : ContDiff ℝ 2 (φ : EuclideanSpace ℝ (ι ⊕ ι) → ℝ) := φ.contDiff.of_le (by simp)
    have hpt : ∀ z : ι → ℂ,
        Δ (φ : EuclideanSpace ℝ (ι ⊕ ι) → ℝ) (e z) • uE (e z) =
          ∑ j : ι, u z * TauCeti.conjWirtingerDeriv
            (fun w ↦ (4 : ℂ) * TauCeti.wirtingerDeriv
              (fun y ↦ ((φ : EuclideanSpace ℝ (ι ⊕ ι) → ℝ) (e y) : ℂ)) w (Pi.single j 1))
            z (Pi.single j 1) := fun z ↦ by
      have hlap := laplacian_comp_complexToRealEuclidean hφ_c2 (e z)
      rw [show (TauCeti.complexToRealEuclidean ι).symm (e z) = z from e.symm_apply_apply z] at hlap
      change Δ (φ : EuclideanSpace ℝ (ι ⊕ ι) → ℝ) (e z) • u (e.symm (e z)) = _
      rw [e.symm_apply_apply, Complex.real_smul, hlap, mul_comm _ (u z), Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfun : (fun w ↦ (4 : ℂ) * TauCeti.wirtingerDeriv
          (fun y ↦ ((φ : EuclideanSpace ℝ (ι ⊕ ι) → ℝ) (e y) : ℂ)) w (Pi.single j 1)) =
          (4 : ℂ) • fun w ↦ TauCeti.wirtingerDeriv
            (fun y ↦ ((φ : EuclideanSpace ℝ (ι ⊕ ι) → ℝ) (e y) : ℂ)) w (Pi.single j 1) := rfl
      rw [hfun, TauCeti.conjWirtingerDeriv_const_smul, smul_apply, smul_eq_mul, mul_left_comm]
    simp_rw [hcoe, hpt]
    let ψ_j : ι → (ι → ℂ) → ℂ := fun j w ↦ (4 : ℂ) * TauCeti.wirtingerDeriv
      (fun y ↦ ((φ : EuclideanSpace ℝ (ι ⊕ ι) → ℝ) (e y) : ℂ)) w (Pi.single j 1)
    have hψ_smooth : ∀ j, ContDiff ℝ ∞ (ψ_j j) := fun j ↦ by
      have hdf : ContDiff ℝ ∞ (fderiv ℝ (fun y : ι → ℂ ↦
          ((φ : EuclideanSpace ℝ (ι ⊕ ι) → ℝ) (e y) : ℂ))) :=
        (ofRealCLM.contDiff.comp (φ.contDiff.comp e.contDiff)).fderiv_right (by simp)
      simp only [ψ_j, TauCeti.wirtingerDeriv_apply]
      exact contDiff_const.mul (((hdf.clm_apply contDiff_const).sub
        ((hdf.clm_apply contDiff_const).const_smul I)).const_smul (2 : ℂ)⁻¹)
    have hψ_supp_sub : ∀ j, tsupport (ψ_j j) ⊆ tsupport (φ ∘ e) := fun j ↦
      closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz <| by
        have hev : (fun y : ι → ℂ ↦ ((φ : EuclideanSpace ℝ (ι ⊕ ι) → ℝ) (e y) : ℂ)) =ᶠ[𝓝 z] 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hz0).mono fun y hy ↦ by
            have hy0 : (φ : EuclideanSpace ℝ (ι ⊕ ι) → ℝ) (e y) = 0 := hy
            simp [hy0]
        change (4 : ℂ) * TauCeti.wirtingerDeriv _ z (Pi.single j 1) = 0
        rw [hev.wirtingerDeriv_eq, TauCeti.wirtingerDeriv_apply]; simp) (isClosed_tsupport _)
    have hψ_cpt : ∀ j, HasCompactSupport (ψ_j j) := fun j ↦
      (φ.hasCompactSupport.comp_homeomorph e.toHomeomorph).of_isClosed_subset
        (isClosed_tsupport _) (hψ_supp_sub j)
    have hψ_Ω : ∀ j, tsupport (ψ_j j) ⊆ Ω := fun j z hz ↦ by
      simpa [ΩE] using φ.tsupport_subset (tsupport_comp_subset_preimage
        (φ : EuclideanSpace ℝ (ι ⊕ ι) → ℝ) e.continuous (hψ_supp_sub j hz))
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_mul_conjWirtingerDeriv_of_locallyIntegrableOn h.locallyIntegrableOn
        (hψ_smooth j) (by simp) (hψ_cpt j) (hψ_Ω j) _]
    exact Finset.sum_eq_zero fun j _ ↦ by
      simpa using h.integral_mul_conjWirtingerDeriv_eq_neg (hψ_smooth j) (hψ_cpt j) (hψ_Ω j) j
  obtain ⟨vE, hvE_harm, huvE⟩ := huE_harm.exists_harmonicOnNhd_ae_eq
  let v : (ι → ℂ) → ℂ := vE ∘ e
  have hv_c1 : ContDiffOn ℝ 1 v Ω :=
    (hvE_harm.contDiffOn.of_le one_le_two).comp e.contDiff.contDiffOn fun z hz ↦ by
      simpa [ΩE] using hz
  have huv : u =ᵐ[μ.restrict Ω] v := by
    have hae := ae_imp_of_ae_restrict huvE
    rw [ae_iff, hν_eq, hme.measurableEmbedding.map_apply μ _] at hae
    rw [EventuallyEq, ae_restrict_iff' hΩ.measurableSet, ae_iff]
    have hsub : {z | ¬(z ∈ Ω → u z = v z)} ⊆
        hme ⁻¹' {x | ¬(x ∈ (ΩE : Set _) → uE x = vE x)} := fun z hz h_imp ↦
      hz fun hzΩ ↦ by simpa [uE, v, hcoe] using h_imp (by simpa [ΩE, hcoe] using hzΩ)
    exact measure_mono_null hsub hae
  refine ⟨v, fun z hz ↦ (differentiableAt_of_conjWirtingerDeriv_single_eq_zero
    ((hv_c1.differentiableOn one_ne_zero z hz).differentiableAt (hΩ.mem_nhds hz)) fun j ↦ ?_
      ).differentiableWithinAt, huv⟩
  exact Measure.eqOn_open_of_ae_eq
    ((hasWeakDelBarOn_of_contDiffOn (μ := μ) hΩ hv_c1).ae_eq (h.congr_ae hΩ huv) hΩ j) hΩ
    (hv_c1.conjWirtingerDeriv_apply_of_isOpen hΩ (m := 0) (by norm_num) _).continuousOn
    continuousOn_const hz

end WeylRegularity

end Complex
