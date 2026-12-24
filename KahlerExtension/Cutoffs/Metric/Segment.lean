module

public import KahlerExtension.Foundations.AffineSection.Affine
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Local consequences of bounding the length of straight segments

In Lemma 3.1 of the manuscript the metric is continuous in the section.
A uniform local bound gives local Lipschitz continuity of the distance.
Continuity in a single direction gives the precise one-sided speed used
in the differential inequality. The bound restricts to affine sections.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped InnerProductSpace
open scoped NNReal

namespace KahlerExtension

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Upper bounds for the Hermitian speed of the straight segment control
the variation of the function along that segment. -/
def HasSegmentBound (D : Set E) (q : E → E → ℝ) (ρ : E → ℝ) : Prop :=
  ∀ (x v : E) (C : ℝ), 0 ≤ C →
    (∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ D) →
    (∀ t ∈ Icc (0 : ℝ) 1, 2 * q (x + t • v) v ≤ C ^ 2) →
    |ρ (x + v) - ρ x| ≤ C

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Set E} {ρ : E → ℝ} {A : E → E →L[ℂ] E}

/-- A function with a segment bound for a form continuous on the open set D is locally Lipschitz
on D. -/
theorem HasSegmentBound.locallyLipschitzOn (hs : HasSegmentBound D (formValue ∘ A) ρ)
    (hD : IsOpen D) (hA : ContinuousOn A D) :
    LocallyLipschitzOn D ρ := by
  intro x hx
  have hAx : ContinuousAt A x := hA.continuousAt (hD.mem_nhds hx)
  have hn : ∀ᶠ z in 𝓝 x, ‖A z‖ < ‖A x‖ + 1 :=
    hAx.norm.eventually_lt_const (by linarith)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hD.mem_nhds hx) hn)
  let M : ℝ := 2 * (‖A x‖ + 1)
  let L : ℝ≥0 := ⟨Real.sqrt M, Real.sqrt_nonneg _⟩
  refine ⟨L, ball x δ, nhdsWithin_le_nhds (ball_mem_nhds x hδ), ?_⟩
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro y hy z hz
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hsqrt : (Real.sqrt M) ^ 2 = M := Real.sq_sqrt hM
  have hbound (w : E) (hw : w ∈ ball x δ) (v : E) :
      2 * formValue (A w) v ≤ (Real.sqrt M * ‖v‖) ^ 2 := by
    have hwA : ‖A w‖ < ‖A x‖ + 1 := (hδsub hw).2
    have h1 := Complex.abs_re_le_norm (⟪v, A w v⟫_ℂ)
    have h2 := norm_inner_le_norm (𝕜 := ℂ) v (A w v)
    have h3 := (A w).le_opNorm v
    have hn := norm_nonneg v
    have hq : formValue (A w) v ≤ (‖A x‖ + 1) * ‖v‖ ^ 2 := by
      calc
        _ ≤ ‖⟪v, A w v⟫_ℂ‖ := (le_abs_self _).trans h1
        _ ≤ ‖v‖ * ‖A w v‖ := h2
        _ ≤ ‖v‖ * (‖A w‖ * ‖v‖) := mul_le_mul_of_nonneg_left h3 hn
        _ ≤ (‖A x‖ + 1) * ‖v‖ ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hwA)) (sq_nonneg ‖v‖)]
    calc
      _ ≤ 2 * ((‖A x‖ + 1) * ‖v‖ ^ 2) := by linarith
      _ = (Real.sqrt M * ‖v‖) ^ 2 := by rw [mul_pow, hsqrt]; dsimp [M]; ring
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (z - y) ∈ D := by
    intro t ht
    exact (hδsub ((convex_ball x δ).add_smul_sub_mem hy hz ht)).1
  have hq : ∀ t ∈ Icc (0 : ℝ) 1,
      2 * (formValue ∘ A) (y + t • (z - y)) (z - y) ≤
        (Real.sqrt M * ‖z - y‖) ^ 2 := by
    intro t ht
    exact hbound _ ((convex_ball x δ).add_smul_sub_mem hy hz ht) _
  have hh := hs y (z - y) (Real.sqrt M * ‖z - y‖) (by positivity) hseg hq
  simp only [add_sub_cancel] at hh
  rw [Real.dist_eq, dist_eq_norm]
  change |ρ y - ρ z| ≤ Real.sqrt M * ‖y - z‖
  simpa [abs_sub_comm, norm_sub_rev] using hh

/-- A function ρ with a segment bound for a form continuous on the open set D has one-sided speed
at most √(2 `formValue (A x) v`). For every x in D, v and ε > 0, |ρ(x + t v) - ρ(x)| ≤ t (√(2
`formValue (A x) v`) + ε) for all small t > 0. -/
theorem HasSegmentBound.speed (hs : HasSegmentBound D (formValue ∘ A) ρ)
    (hD : IsOpen D) (hA : ContinuousOn A D) (x : E) (hx : x ∈ D)
    (v : E) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      |ρ (x + t • v) - ρ x| ≤ t * (Real.sqrt (2 * formValue (A x) v) + ε) := by
  let c : ℝ := Real.sqrt (2 * formValue (A x) v) + ε
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hbase : 2 * formValue (A x) v ≤ (Real.sqrt (2 * formValue (A x) v)) ^ 2 := by
    by_cases h : 0 ≤ 2 * formValue (A x) v
    · rw [Real.sq_sqrt h]
    · exact (le_of_not_ge h).trans (sq_nonneg _)
  have hlt : 2 * formValue (A x) v < c ^ 2 := by
    dsimp [c]
    nlinarith [Real.sqrt_nonneg (2 * formValue (A x) v)]
  have hcont : ContinuousAt (fun z => 2 * formValue (A z) v) x := by
    unfold formValue
    exact continuousAt_const.mul ((continuousAt_const.inner
      ((hA.continuousAt (hD.mem_nhds hx)).clm_apply continuousAt_const) (𝕜 := ℂ)).re)
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ D ∧ 2 * formValue (A z) v ≤ c ^ 2 := by
    filter_upwards [hD.mem_nhds hx, hcont.eventually_lt_const hlt] with z hz hzq
    exact ⟨hz, le_of_lt hzq⟩
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hnear
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ ball x δ := by
    have h : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    apply eventually_nhdsWithin_of_eventually_nhds
    apply h.continuousAt.preimage_mem_nhds
    simpa using ball_mem_nhds x hδ
  filter_upwards [hevent, self_mem_nhdsWithin] with t ht htpos
  have ht0 : 0 < t := htpos
  have hxball : x ∈ ball x δ := mem_ball_self hδ
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, x + s • (t • v) ∈ D := by
    intro s hs'
    apply (hδsub ?_).1
    have h := (convex_ball x δ).add_smul_sub_mem hxball ht hs'
    simpa using h
  have hq : ∀ s ∈ Icc (0 : ℝ) 1,
      2 * (formValue ∘ A) (x + s • (t • v)) (t • v) ≤ (t * c) ^ 2 := by
    intro s hs'
    have hball := (convex_ball x δ).add_smul_sub_mem hxball ht hs'
    have hq0 : 2 * formValue (A (x + s • (t • v))) v ≤ c ^ 2 := by
      apply (hδsub ?_).2
      simpa using hball
    have hh := mul_le_mul_of_nonneg_left hq0 (sq_nonneg t)
    have hform : formValue (A (x + s • (t • v))) (t • v) =
        t ^ 2 * formValue (A (x + s • (t • v))) v := by
      simpa [← RCLike.real_smul_eq_coe_smul (K := ℂ), Complex.normSq_ofReal, pow_two] using
        (formValue_smul (A (x + s • (t • v))) (t : ℂ) v)
    dsimp only [Function.comp_apply]
    rw [hform, mul_pow]
    nlinarith
  have hresult := hs x (t • v) (t * c) (mul_nonneg (le_of_lt ht0) hc) hseg hq
  exact hresult

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [FiniteDimensional ℂ E]

/-- A segment bound on D restricts to the affine section a + L(S), with the restricted form and
the restricted function. -/
theorem HasSegmentBound.section (hs : HasSegmentBound D (formValue ∘ A) ρ)
    (a : E) (L : S →ₗᵢ[ℂ] E) :
    HasSegmentBound (sectionMap a L ⁻¹' D) (formValue ∘ sectionForm a L A)
      (ρ ∘ sectionMap a L) := by
  intro x v C hC hseg hq
  simp only [Function.comp_apply, sectionMap, map_add, ← add_assoc]
  apply hs (sectionMap a L x) (L v) C hC
  · intro t ht
    have h := hseg t ht
    have hL : L (t • v) = t • L v := L.toLinearMap.map_smul_of_tower t v
    simpa only [sectionMap, map_add, hL, add_assoc, mem_preimage] using h
  · intro t ht
    have h := hq t ht
    simp only [Function.comp_apply, sectionForm_apply] at h
    have hL : L (t • v) = t • L v := L.toLinearMap.map_smul_of_tower t v
    simpa only [sectionMap, map_add, hL, add_assoc, Function.comp_apply] using h

end KahlerExtension
