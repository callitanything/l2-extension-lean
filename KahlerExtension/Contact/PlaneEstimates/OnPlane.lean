module

public import KahlerExtension.Contact.PlaneEstimates.Poles
public import KahlerExtension.Contact.PlaneEstimates.SmoothClosure
public import KahlerExtension.Contact.PlaneEstimates.PolarMass

/-!
# The two estimates on almost every translate

The tests in Lemma 6.1 come from restricting one fixed outer
cutoff. The constant is written using only ambient bounds, before
the translate and before the form.
-/

public section

noncomputable section

open Set Filter MeasureTheory Topology Metric
open scoped InnerProductSpace ContDiff ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E} {q : E → ℝ} {p : E} {r : ℝ}

/-- Restriction of one ambient cutoff θ to the translates of a two-plane `P` on which q has the
Levi bound c |·|². The numbers t, s and B are a positive level of q, an upper bound for q on the
support of θ, and an upper bound for the Levi form of θ. On `N` one has θ = 1 and q ≥ 2 t, and `F`
contains the points of the support of dθ with q ≥ t. The function u is a global C² function with
the values and the Levi form of q on the support of θ. On almost every translate of `P` the mass
tests hold with the constants 3 (t / 2)² c, s³ and B, and the cutoffs for closedness exist. The
constants do not depend on the translate. -/
theorem HasContactPoles.tests_on_plane (h : HasContactPoles D p r q)
    {θ u : E → ℝ} {N F : Set E} {t c s B : ℝ}
    (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ ball p r)
    (hθ₀ : ∀ z, 0 ≤ θ z) (hθn : ∀ z ∈ N, θ z = 1 ∧ 2 * t ≤ q z)
    (hB : ∀ z v, leviValue θ z v ≤ B * ‖v‖ ^ 2)
    (hf : tsupport (fderiv ℝ θ) ∩ {z | t ≤ q z} ⊆ F)
    (ht : 0 < t) (hc : 0 < c) (hs : 0 ≤ s)
    (hu : ContDiff ℝ 2 u)
    (he : ∀ z ∈ tsupport θ, u z = q z ∧ ∀ v, leviValue u z v = leviValue q z v)
    (hup : ∀ z ∈ tsupport θ, q z ≤ s)
    {P : Submodule ℂ E} (hd : Module.finrank ℂ P = 2)
    (hl : ∀ z ∈ closedBall p r, ∀ v ∈ P, c * ‖v‖ ^ 2 ≤ leviValue q z v) :
    ∀ᵐ y ∂complexVolume ↥(Pᗮ),
      let L := sectionMap y.val P.subtypeₗᵢ
      HasPlaneMassTests (L ⁻¹' D) (L ⁻¹' N) (L ⁻¹' F)
        (3 * (t / 2) ^ 2 * c) (s ^ 3) B ∧ HasPlaneCutoffs (L ⁻¹' D) (L ⁻¹' N) := by
  have hpoles := h P hd ⟨c, hc, hl⟩
  filter_upwards [hpoles] with y hy
  dsimp only at hy ⊢
  let L := sectionMap y.val P.subtypeₗᵢ
  let θP := θ ∘ L
  let uP := u ∘ L
  let S := tsupport θP
  have hmap : ContDiff ℝ 2 L := by
    dsimp [L, sectionMap, Function.comp_def]
    exact contDiff_const.add (P.subtypeₗᵢ.toContinuousLinearMap.restrictScalars ℝ).contDiff
  have hθP : ContDiff ℝ 2 θP := hθ.comp hmap
  have huP : ContDiff ℝ 2 uP := hu.comp hmap
  have hSsub : S ⊆ L ⁻¹' tsupport θ := tsupport_section_subset y.val P.subtypeₗᵢ θ
  have hSc : IsCompact S := by
    apply (compact_section_preimage y.val P.subtypeₗᵢ hθc).of_isClosed_subset (isClosed_tsupport _)
    exact hSsub
  have hSball : S ⊆ L ⁻¹' ball p r := hSsub.trans (preimage_mono hθs)
  have heq (z : P) (hz : z ∈ S) : uP z = q (L z) := (he (L z) (hSsub hz)).1
  have hset : S ∩ {z | t ≤ q (L z)} = S ∩ {z | t ≤ uP z} := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor <;> intro hz <;> exact ⟨hz.1, by simpa [heq z hz.1] using hz.2⟩
  have hp : HasPlanePoles (L ⁻¹' D) S (S ∩ {z | t ≤ uP z}) := by
    have hh := hy S hSc hSball t ht
    change HasPlanePoles (L ⁻¹' D) S (S ∩ {z | t ≤ q (L z)}) at hh
    rwa [hset] at hh
  have hNs : L ⁻¹' N ⊆ S := by
    intro z hz
    apply subset_tsupport θP
    change θ (L z) ≠ 0
    rw [(hθn (L z) hz).1]
    norm_num
  have hNk : L ⁻¹' N ⊆ S ∩ {z | t ≤ uP z} := by
    intro z hz
    have hzs := hNs hz
    refine ⟨hzs, ?_⟩
    change t ≤ uP z
    rw [heq z hzs]
    linarith [(hθn (L z) hz).2]
  have hθPc : HasCompactSupport θP := hSc
  have hlevia (f : E → ℝ) (hf : ContDiff ℝ 2 f) (z v : P) :
      leviValue (f ∘ L) z v = leviValue f (L z) (v : E) := by
    simpa [L, sectionMap, Function.comp_def] using
      leviValue_affine y.val P.subtypeₗᵢ.toContinuousLinearMap z v hf.contDiffAt
  have hmass : HasPlaneMassTests (L ⁻¹' D) (L ⁻¹' N) (L ⁻¹' F)
      (3 * (t / 2) ^ 2 * c) (s ^ 3) B := by
    apply hp.massTests hθP hθPc
    · intro z
      exact hθ₀ (L z)
    · intro z hz
      exact (hθn (L z) hz).1
    · intro z v
      rw [show θP = θ ∘ L from rfl, hlevia θ hθ]
      simpa using hB (L z) (v : E)
    · intro z hz
      have hzs := (tsupport_fderiv_subset ℝ) hz.1
      have hder := tsupport_section_fderiv y.val P.subtypeₗᵢ (hθ.differentiable (by norm_num)) hz.1
      apply hf
      exact ⟨hder, by simpa [heq z hzs] using hz.2⟩
    · exact ht
    · exact hc
    · exact hs
    · exact huP
    · intro z hz
      rw [heq z hz]
      exact hup (L z) (hSsub hz)
    · intro z hz v
      rw [show uP = u ∘ L from rfl, hlevia u hu, (he (L z) (hSsub hz)).2 (v : E)]
      have hh := hl (L z) (ball_subset_closedBall (hθs (hSsub hz))) (v : E) v.property
      simpa using hh
    · intro z hz
      rw [heq z (hNs hz)]
      exact (hθn (L z) hz).2
  exact ⟨hmass, hp.cutoffs hNs hNk⟩

end KahlerExtension
