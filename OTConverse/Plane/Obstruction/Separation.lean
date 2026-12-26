module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# A separating probability measure

Each member of a convex family clears the lower bound at some point. The point may depend on
the function. The conclusion replaces these choices by one probability measure that works
for the whole family.
-/

public section
noncomputable section

open Metric Set Filter Topology MeasureTheory
open scoped ENNReal CompactlySupported

namespace OTConverse

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- A convex family of continuous functions that is not uniformly below a fixed constant
admits a probability measure whose integral has the same lower bound throughout the family. -/
theorem probability_of_convex_lower_bound (A : Set C(X, ℝ)) (hA : Convex ℝ A)
    (hne : A.Nonempty) (C : ℝ) (hbound : ∀ f ∈ A, ∃ x, -C ≤ f x) :
    ∃ (μ : Measure X), IsProbabilityMeasure μ ∧ ∀ f ∈ A, -C ≤ ∫ x, f x ∂μ := by
  let S : Set C(X, ℝ) := {f | ∃ ε : ℝ, 0 < ε ∧ ∀ x, f x ≤ -C - ε}
  have hsopen : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro f hf
    obtain ⟨ε, hε, hfε⟩ := hf
    refine ⟨ε / 2, by positivity, ?_⟩
    intro g hg
    refine ⟨ε / 2, by positivity, ?_⟩
    intro x
    have hd := ContinuousMap.dist_apply_le_dist x (f := g) (g := f)
    have hh : dist (g x) (f x) < ε / 2 := lt_of_le_of_lt hd hg
    rw [Real.dist_eq] at hh
    have hh' := (abs_lt.mp hh).2
    linarith [hfε x]
  have hsconv : Convex ℝ S := by
    intro f hf g hg α β hα hβ hab
    obtain ⟨ε, hε, hfε⟩ := hf
    obtain ⟨η, hη, hgη⟩ := hg
    refine ⟨min ε η, lt_min hε hη, ?_⟩
    intro x
    have h1 := mul_le_mul_of_nonneg_left (hfε x) hα
    have h2 := mul_le_mul_of_nonneg_left (hgη x) hβ
    have h3 := mul_le_mul_of_nonneg_left (min_le_left ε η) hα
    have h4 := mul_le_mul_of_nonneg_left (min_le_right ε η) hβ
    simp only [add_apply, smul_apply, smul_eq_mul]
    nlinarith [congrArg (fun t : ℝ => t * (-C - min ε η)) hab]
  have hdisj : Disjoint S A := by
    rw [Set.disjoint_left]
    intro f hf hfa
    obtain ⟨ε, hε, hfε⟩ := hf
    obtain ⟨x, hx⟩ := hbound f hfa
    linarith [hfε x]
  obtain ⟨Λ, u, hS, hΛ⟩ := geometric_hahn_banach_open hsconv hsopen hA hdisj
  have hpos (g : C(X, ℝ)) (hg : 0 ≤ g) : 0 ≤ Λ g := by
    by_contra hn
    have hn' : Λ g < 0 := lt_of_not_ge hn
    let t : ℝ := (|Λ (ContinuousMap.const X (-C - 1))| + |u| + 1) / (-Λ g)
    have ht : 0 ≤ t := le_of_lt (div_pos (by positivity) (by linarith))
    let q : C(X, ℝ) := ContinuousMap.const X (-C - 1) - t • g
    have hq : q ∈ S := by
      refine ⟨1, zero_lt_one, ?_⟩
      intro x
      have hgx : 0 ≤ g x := hg x
      simp only [q, sub_apply, ContinuousMap.const_apply,
        smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg ht hgx]
    have h := hS q hq
    have htval : t * (-Λ g) = |Λ (ContinuousMap.const X (-C - 1))| + |u| + 1 := by
      dsimp [t]; field_simp [ne_of_lt hn']
    have h1 := le_abs_self (Λ (ContinuousMap.const X (-C - 1)))
    have h2 := neg_le_abs (Λ (ContinuousMap.const X (-C - 1)))
    have h3 := le_abs_self u
    have h4 := neg_le_abs u
    simp only [q, map_sub, map_smul, smul_eq_mul] at h
    nlinarith
  have hmono (f g : C(X, ℝ)) (hfg : f ≤ g) : Λ f ≤ Λ g := by
    have h := hpos (g - f) (by intro x; simpa using sub_nonneg.mpr (hfg x))
    simpa using h
  have hΛone : 0 < Λ 1 := by
    have hnonneg := hpos 1 (by intro x; norm_num)
    by_contra hn
    have hzero : Λ 1 = 0 := le_antisymm (le_of_not_gt hn) hnonneg
    obtain ⟨f, hf⟩ := hne
    have hl : -(‖f‖ : ℝ) • (1 : C(X, ℝ)) ≤ f := by
      intro x
      simpa using ContinuousMap.neg_norm_le_apply f x
    have hu : f ≤ (‖f‖ : ℝ) • (1 : C(X, ℝ)) := by
      intro x
      simpa using ContinuousMap.apply_le_norm f x
    have hl' := hmono _ _ hl
    have hu' := hmono _ _ hu
    have hfzero : Λ f = 0 := by
      simp only [map_smul, smul_eq_mul, hzero, mul_zero] at hl' hu'
      linarith
    let q : C(X, ℝ) := ContinuousMap.const X (-C - 1)
    have hq : q ∈ S := ⟨1, zero_lt_one, by intro x; simp [q]⟩
    have hqs : Λ q = 0 := by
      have hqeq : q = (-C - 1) • (1 : C(X, ℝ)) := by ext x; simp [q]
      rw [hqeq, map_smul, smul_eq_mul, hzero, mul_zero]
    have h := hS q hq
    have h' := hΛ f hf
    linarith
  let T : C(X, ℝ) →ₗ[ℝ] ℝ := (Λ 1)⁻¹ • Λ.toLinearMap
  have hTpos : ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ T f := by
    intro f hf
    exact mul_nonneg (inv_nonneg.mpr hΛone.le) (hpos f hf)
  let P : C_c(X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun f => T f.toContinuousMap
      map_add' := by
        intro f g
        have he : (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := by ext x; rfl
        rw [he, map_add]
      map_smul' := by
        intro c f
        have he : (c • f).toContinuousMap = c • f.toContinuousMap := by ext x; rfl
        rw [he, map_smul]; rfl }
    (by intro f hf; exact hTpos f.toContinuousMap hf)
  let μ := RealRMK.rieszMeasure P
  have hμ : IsProbabilityMeasure μ := by
    constructor
    have hconst : (∫ _ : X, (1 : ℝ) ∂μ) = 1 := by
      let o : C_c(X, ℝ) := ⟨1, HasCompactSupport.of_compactSpace _⟩
      have hh := RealRMK.integral_rieszMeasure P o
      change (∫ _ : X, (1 : ℝ) ∂μ) = (Λ 1)⁻¹ * Λ 1 at hh
      simpa [hΛone.ne'] using hh
    apply (ENNReal.toReal_eq_one_iff _).mp
    simpa [measureReal_def] using hconst
  refine ⟨μ, hμ, ?_⟩
  intro f hf
  let fc : C_c(X, ℝ) := ⟨f, HasCompactSupport.of_compactSpace _⟩
  have hI : (∫ x, f x ∂μ) = T f := by
    have hh := RealRMK.integral_rieszMeasure P fc
    change (∫ x, f x ∂μ) = T f at hh
    exact hh
  rw [hI]
  have hqc : ContinuousMap.const X (-C) ∈ closure S := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    refine ⟨ContinuousMap.const X (-C - ε / 2), ?_, ?_⟩
    · refine ⟨ε / 2, by positivity, ?_⟩
      intro x
      simp
    · apply (ContinuousMap.dist_lt_iff hε).mpr
      intro x
      simp only [ContinuousMap.const_apply, Real.dist_eq]
      rw [show -C - (-C - ε / 2) = ε / 2 by ring, abs_of_pos (by positivity)]
      linarith
  have hqle : Λ (ContinuousMap.const X (-C)) ≤ u := by
    exact closure_minimal (fun q hq => (hS q hq).le)
      (isClosed_Iic.preimage Λ.continuous) hqc
  have hfc : Λ (ContinuousMap.const X (-C)) = -C * Λ 1 := by
    have he : ContinuousMap.const X (-C) = (-C) • (1 : C(X, ℝ)) := by ext x; simp
    rw [he, map_smul]; rfl
  have hh := hΛ f hf
  rw [hfc] at hqle
  change -C ≤ (Λ 1)⁻¹ * Λ f
  rw [le_inv_mul_iff₀ hΛone]
  nlinarith

end OTConverse
