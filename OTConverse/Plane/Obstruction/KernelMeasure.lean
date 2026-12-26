module

public import OTConverse.Plane.Obstruction.LogKernel
public import OTConverse.Plane.Obstruction.ConvexPSH
public import OTConverse.Plane.Obstruction.Separation

/-!
# A measure of bounded logarithmic potential

The separating measure is chosen once for a convex family of truncated logarithms. The same
measure must work across truncation radii in the square-integrability argument for the
Cauchy transform.
-/

public section
noncomputable section

open Metric Set Filter Topology MeasureTheory
open scoped ENNReal
open KahlerExtension

namespace OTConverse

/-- The continuous logarithmic kernel with a positive truncation radius. -/
def truncatedKernel (a : ℂ) (δ : ℝ) (hδ : 0 < δ) : C(ℂ, ℝ) :=
  ⟨fun z => Real.log (max δ (dist z a)),
    (continuous_const.max (continuous_id.dist continuous_const)).log
      (fun _ => ne_of_gt (lt_of_lt_of_le hδ (le_max_left _ _)))⟩

/-- A nonpolar compact set supports a probability measure with uniformly bounded logarithmic
potential at every positive truncation radius. -/
theorem exists_bounded_log_potential {K : Set ℂ} (hK : IsCompact K)
    (hn : ¬ IsPluripolar K) :
    ∃ (μ : Measure K) (C : ℝ), IsProbabilityMeasure μ ∧
      ∀ a : K, ∀ δ : ℝ, 0 < δ →
        -C ≤ ∫ b : K, Real.log (max δ (dist (a : ℂ) (b : ℂ))) ∂μ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hne : K.Nonempty := by
    by_contra h
    apply hn
    rw [not_nonempty_iff_eq_empty.mp h]
    exact isPluripolar_empty
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).mp hK.isBounded
  let R : ℝ := max R₀ 1
  have hR : 1 ≤ R := le_max_right _ _
  have hRK (a : K) : ‖(a : ℂ)‖ < R := by
    have ha := hR₀ a.property
    have ha' : ‖(a : ℂ)‖ < R₀ := by simpa [mem_ball, dist_zero_right] using ha
    exact ha'.trans_le (le_max_left _ _)
  let p : ℂ := ((R + 2 : ℝ) : ℂ)
  have hp : ‖p‖ = R + 2 := by
    change ‖((R + 2 : ℝ) : ℂ)‖ = R + 2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R + 2)]
  let S : Set C(ℂ, ℝ) := {f | ∃ (a : K) (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 ∧
    f = truncatedKernel a δ hδ}
  let T : C(ℂ, ℝ) →ₗ[ℝ] C(K, ℝ) :=
    { toFun := fun f => ⟨fun a => f a, f.continuous.comp continuous_subtypeVal⟩
      map_add' := by intros; ext x; rfl
      map_smul' := by intros; ext x; rfl }
  let J : C(ℂ, ℝ) →ₗ[ℝ] (ℂ → ℝ) :=
    { toFun := fun f => f
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let A : Set C(K, ℝ) := convexHull ℝ (T '' S)
  have hSne : S.Nonempty := by
    obtain ⟨a, ha⟩ := hne
    refine ⟨truncatedKernel a 1 zero_lt_one, ⟨⟨a, ha⟩, 1, zero_lt_one, le_rfl, rfl⟩⟩
  have hAne : A.Nonempty := by
    obtain ⟨f, hf⟩ := hSne
    exact ⟨T f, subset_convexHull ℝ (T '' S) ⟨f, hf, rfl⟩⟩
  have hpsh : ∀ g ∈ J '' S, IsPSHOn (fun z => (g z : EReal)) univ := by
    rintro g ⟨f, ⟨a, δ, hδ, hδ1, rfl⟩, rfl⟩
    exact truncated_log_distance_psh a hδ
  have hpeak : ∀ g ∈ J '' S, 0 ≤ g p := by
    rintro g ⟨f, ⟨a, δ, hδ, hδ1, rfl⟩, rfl⟩
    have hdist : 1 ≤ dist p a := by
      have htriangle := norm_sub_norm_le p (a : ℂ)
      have ha := hRK a
      rw [hp] at htriangle
      rw [dist_eq_norm]
      linarith
    change 0 ≤ Real.log (max δ (dist p a))
    exact Real.log_nonneg (le_trans hdist (le_max_right _ _))
  let B : ℕ → ℝ := fun n => max 0 (Real.log (1 + n + ‖p‖ + R + 8))
  have hB : ∀ n, 0 ≤ B n := fun n => le_max_left _ _
  have hupper : ∀ (n : ℕ) g, g ∈ J '' S → ∀ z ∈ ball p 8 ∪ ball (0 : ℂ) (n : ℝ), g z ≤ B n := by
    intro n g hg z hz
    obtain ⟨f, ⟨a, δ, hδ, hδ1, rfl⟩, rfl⟩ := hg
    have hzbound : ‖z‖ < (n : ℝ) + ‖p‖ + 8 := by
      rcases hz with hz | hz
      · have hz' : ‖z - p‖ < 8 := by simpa [mem_ball, dist_eq_norm] using hz
        have hh := norm_add_le (z - p) p
        simp only [sub_add_cancel] at hh
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
        linarith
      · have hz' : ‖z‖ < (n : ℝ) := by simpa [mem_ball, dist_zero_right] using hz
        have hp0 := norm_nonneg p
        linarith
    have hkbound : max δ (dist z a) ≤ 1 + n + ‖p‖ + R + 8 := by
      apply max_le
      · have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
        have hp0 := norm_nonneg p
        linarith
      · rw [dist_eq_norm]
        have hh := norm_sub_le z (a : ℂ)
        have ha := hRK a
        linarith
    change Real.log (max δ (dist z a)) ≤ B n
    exact (Real.log_le_log (lt_of_lt_of_le hδ (le_max_left _ _)) hkbound).trans (le_max_right _ _)
  have hbound : ∃ C : ℝ, ∀ f ∈ A, ∃ a : K, -C ≤ f a := by
    by_contra hc
    push Not at hc
    have hdeep : ∀ M : ℝ, ∃ g ∈ convexHull ℝ (J '' S), ∀ z ∈ K, g z ≤ -M := by
      intro M
      obtain ⟨f, hf, hneg⟩ := hc M
      have hf' : f ∈ T '' (convexHull ℝ S) := by
        rw [T.image_convexHull]
        exact hf
      obtain ⟨F, hF, rfl⟩ := hf'
      refine ⟨J F, ?_, ?_⟩
      · rw [← J.image_convexHull]
        exact ⟨F, hF, rfl⟩
      · intro z hz
        exact le_of_lt (hneg ⟨z, hz⟩)
    exact hn (polar_of_deep_convex_combinations hpsh hpeak B hB hupper hdeep)
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨μ, hμ, hμbound⟩ := probability_of_convex_lower_bound A
    (convex_convexHull ℝ (T '' S)) hAne C hC
  refine ⟨μ, C, hμ, ?_⟩
  intro a δ hδ
  have hδ' : 0 < min δ 1 := lt_min hδ zero_lt_one
  let k := truncatedKernel a (min δ 1) hδ'
  have hk : k ∈ S := ⟨a, min δ 1, hδ', min_le_right _ _, rfl⟩
  have hkmem : T k ∈ A := subset_convexHull ℝ (T '' S) ⟨k, hk, rfl⟩
  have hi := hμbound (T k) hkmem
  let : IsProbabilityMeasure μ := hμ
  have hle : ∀ b : K, Real.log (max (min δ 1) (dist (a : ℂ) (b : ℂ))) ≤
      Real.log (max δ (dist (a : ℂ) (b : ℂ))) := by
    intro b
    apply Real.log_le_log (lt_of_lt_of_le hδ' (le_max_left _ _))
    exact max_le_max (min_le_left _ _) le_rfl
  have hcont (η : ℝ) (hη : 0 < η) : Continuous (fun b : K =>
      Real.log (max η (dist (a : ℂ) (b : ℂ)))) := by
    apply (continuous_const.max (continuous_const.dist continuous_subtypeVal)).log
    intro b
    exact ne_of_gt (lt_of_lt_of_le hη (le_max_left _ _))
  have hint := integral_mono (μ := μ)
    ((hcont _ hδ').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hcont _ hδ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hle
  apply le_trans _ hint
  simpa [T, k, truncatedKernel, dist_comm] using hi

end OTConverse
