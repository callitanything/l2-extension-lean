module

public import KahlerExtension.Cutoffs.Metric.Segment
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Uniform comparison for a positive definite field

For smoothing the cutoffs of Lemma 3.1(a), compare the metric in all
directions simultaneously near a compact set.
-/

public section

noncomputable section

open Set Metric Filter Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {D K : Set E} {A : E → E →L[ℂ] E}

/-- For a continuous positive definite form on the open set D and a compact K in D there is δ > 0
such that, for any two points y, z in the δ-ball about a point of K, both lie in D and the form
at y is at most 4 times the form at z. -/
theorem exists_uniform_form_bound (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    (hA : ContinuousOn A D)
    (hp : ∀ z ∈ D, ∀ v : E, v ≠ 0 → 0 < formValue (A z) v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ ball x δ, ∀ z ∈ ball x δ,
      y ∈ D ∧ z ∈ D ∧ ∀ v, formValue (A y) v ≤ 4 * formValue (A z) v := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let P : Set ((E × E) × E) := {p | p.1.1 ∈ D ∧ p.1.2 ∈ D}
  let G : (E × E) × E → ℝ := fun p => formValue (A p.1.1) p.2 - 4 * formValue (A p.1.2) p.2
  have hP : IsOpen P := (hD.preimage (continuous_fst.comp continuous_fst)).inter
    (hD.preimage (continuous_snd.comp continuous_fst))
  have hG : ContinuousOn G P := by
    have hy : ContinuousOn (fun p : (E × E) × E => A p.1.1) P :=
      hA.comp (continuous_fst.comp continuous_fst).continuousOn (fun p hp => hp.1)
    have hz : ContinuousOn (fun p : (E × E) × E => A p.1.2) P :=
      hA.comp (continuous_snd.comp continuous_fst).continuousOn (fun p hp => hp.2)
    have hv : ContinuousOn (fun p : (E × E) × E => p.2) P := continuous_snd.continuousOn
    dsimp [G, formValue]
    exact (hv.inner (hy.clm_apply hv) (𝕜 := ℂ)).re.sub
      (continuousOn_const.mul (hv.inner (hz.clm_apply hv) (𝕜 := ℂ)).re)
  let O : Set ((E × E) × E) := P ∩ G ⁻¹' Iio 0
  have hO : IsOpen O := hG.isOpen_inter_preimage hP isOpen_Iio
  let H : Set ((E × E) × E) := (fun p : E × E => ((p.1, p.1), p.2)) '' (K ×ˢ sphere (0 : E) 1)
  have hH : IsCompact H := by
    apply (hK.prod (isCompact_sphere (0 : E) 1)).image
    fun_prop
  have hHO : H ⊆ O := by
    rintro _ ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩
    have hvnorm : ‖v‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hv
    have hv0 : v ≠ 0 := by intro hvz; simp [hvz] at hvnorm
    have hpos := hp x (hKD hx) v hv0
    refine ⟨⟨hKD hx, hKD hx⟩, ?_⟩
    change formValue (A x) v - 4 * formValue (A x) v < 0
    linarith
  obtain ⟨δ, hδ, hδO⟩ := hH.exists_thickening_subset_open hO hHO
  obtain ⟨ε, hε, hεD⟩ := hK.exists_thickening_subset_open hD hKD
  refine ⟨min δ ε, lt_min hδ hε, ?_⟩
  intro x hx y hy z hz
  have hyδ : dist y x < δ := lt_of_lt_of_le hy (min_le_left _ _)
  have hzδ : dist z x < δ := lt_of_lt_of_le hz (min_le_left _ _)
  have hyD : y ∈ D := hεD (mem_thickening_iff.mpr ⟨x, hx, lt_of_lt_of_le hy (min_le_right _ _)⟩)
  have hzD : z ∈ D := hεD (mem_thickening_iff.mpr ⟨x, hx, lt_of_lt_of_le hz (min_le_right _ _)⟩)
  by_cases hvcase : ∀ v : E, v = 0
  · refine ⟨hyD, hzD, ?_⟩
    intro v
    rw [hvcase v]
    simp [formValue]
  · push Not at hvcase
    obtain ⟨v₀, hv₀⟩ := hvcase
    let u₀ : E := (‖v₀‖⁻¹ : ℝ) • v₀
    have hu₀ : ‖u₀‖ = 1 := by simp [u₀, norm_smul, norm_pos_iff.mpr hv₀ |>.ne']
    have hunit (u : E) (hu : ‖u‖ = 1) :
        y ∈ D ∧ z ∈ D ∧ formValue (A y) u ≤ 4 * formValue (A z) u := by
      have hHmem : ((x,x),u) ∈ H := by
        refine ⟨(x,u), ⟨hx, ?_⟩, rfl⟩
        simpa [mem_sphere, dist_zero_right] using hu
      have hnear : ((y,z),u) ∈ thickening δ H := by
        apply mem_thickening_iff.mpr
        refine ⟨((x,x),u), hHmem, ?_⟩
        simp only [Prod.dist_eq, dist_self, max_lt_iff]
        exact ⟨⟨hyδ, hzδ⟩, hδ⟩
      have ho := hδO hnear
      refine ⟨ho.1.1, ho.1.2, ?_⟩
      have hlt : formValue (A y) u - 4 * formValue (A z) u < 0 := ho.2
      linarith
    obtain ⟨hyD, hzD, _⟩ := hunit u₀ hu₀
    refine ⟨hyD, hzD, ?_⟩
    intro v
    by_cases hv : v = 0
    · simp [hv, formValue]
    · let u : E := (‖v‖⁻¹ : ℝ) • v
      have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : ‖u‖ = 1 := by simp [u, norm_smul, ne_of_gt hvpos]
      have h := (hunit u hu).2.2
      have hvrep : ((‖v‖ : ℝ) : ℂ) • u = v := by
        calc
          _ = (‖v‖ : ℝ) • u := (RCLike.real_smul_eq_coe_smul (K := ℂ) ‖v‖ u).symm
          _ = v := by simp [u, smul_smul, ne_of_gt hvpos]
      have hyq := formValue_smul (A y) ((‖v‖ : ℝ) : ℂ) u
      have hzq := formValue_smul (A z) ((‖v‖ : ℝ) : ℂ) u
      rw [hvrep] at hyq hzq
      simp only [Complex.normSq_ofReal] at hyq hzq
      rw [hyq, hzq]
      nlinarith [sq_nonneg ‖v‖]

end KahlerExtension
