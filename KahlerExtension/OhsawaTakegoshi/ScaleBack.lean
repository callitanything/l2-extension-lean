module

public import KahlerExtension.OhsawaTakegoshi.HaarScale
public import KahlerExtension.OhsawaTakegoshi.Flag

/-!
# Cost of rescaling the hyperplane estimate

The two real dimensions in the normal direction leave the factor r²
in Lemma 2.3. The same change of variables works in any codimension.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] [MeasurableSpace S] [BorelSpace S] {D : Set E} {φ : E → EReal} {a : E}
  {L : S →ₗᵢ[ℂ] E} {r C : ℝ≥0} {k : ℕ}

/-- Let the section have complex codimension k and let r > 0. If the extension estimate holds
with constant C for the domain r⁻¹ D, the section through r⁻¹ a and the weight z ↦ φ (r z), then
it holds for D, the section through a and φ with constant r^(2k) C. -/
theorem HasExtensionEstimate.scale_back (hr : 0 < r)
    (hdim : finrank ℂ S + k = finrank ℂ E)
    (h : HasExtensionEstimate (complexVolume E) (complexVolume S)
      ((fun z : E => (r : ℝ) • z) ⁻¹' D)
      (sectionMap ((r : ℝ)⁻¹ • a) L) (fun z => φ ((r : ℝ) • z)) C) :
    HasExtensionEstimate (complexVolume E) (complexVolume S) D
      (sectionMap a L) φ (r ^ (2 * k) * C) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hr'
  let d : ℝ := r
  have hd0 : d ≠ 0 := hr0
  let S₀ : Set S := sectionMap a L ⁻¹' D
  let D' : Set E := (fun z : E => d • z) ⁻¹' D
  let L' := sectionMap (d⁻¹ • a) L
  have hscale (z : S) : d • L' z = sectionMap a L (d • z) := by
    simp [L', sectionMap, smul_add, smul_smul, hd0, ← Complex.coe_smul, map_smul]
  have hset : L' ⁻¹' D' = (fun z : S => d • z) ⁻¹' S₀ := by
    ext z
    change d • L' z ∈ D ↔ sectionMap a L (d • z) ∈ D
    rw [hscale]
  intro f hf hfin
  let g : S → ℂ := fun z => f (d • z)
  have hg : DifferentiableOn ℂ g (L' ⁻¹' D') := by
    intro z hz
    have hs : d • z ∈ S₀ := by
      change z ∈ (fun z : S => d • z) ⁻¹' S₀
      rw [← hset]; exact hz
    have hmap : Differentiable ℂ (fun z : S => d • z) := by
      convert (((d : ℂ) • ContinuousLinearMap.id ℂ S).differentiable) using 1
      ext z
      simp
    exact (hf (d • z) hs).comp z hmap.differentiableAt.differentiableWithinAt (by
      intro y hy
      change y ∈ (fun z : S => d • z) ⁻¹' S₀
      rw [← hset]; exact hy)
  have hsec := weightedIntegral_dilate (μ := complexVolume S) hr' S₀ f (φ ∘ sectionMap a L)
  have hφ : (fun z : S => φ (d • L' z)) = (fun z => (φ ∘ sectionMap a L) (d • z)) := by
    funext z; rw [hscale]; rfl
  have hgin : weightedIntegral (complexVolume S) (L' ⁻¹' D') g (fun z => φ (d • L' z)) < ⊤ := by
    rw [hset, hφ]
    have hfactor : ENNReal.ofReal d ^ finrank ℝ S ≠ 0 := by
      exact pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr hr')
    exact ENNReal.lt_top_of_mul_ne_top_right (by rw [← hsec]; exact hfin.ne) hfactor
  obtain ⟨G, hG, hGeq, hGbound⟩ := h g hg hgin
  let H : E → ℂ := fun z => G (d⁻¹ • z)
  refine ⟨H, ?_, ?_, ?_⟩
  · intro z hz
    have hmap : Differentiable ℂ (fun z : E => d⁻¹ • z) := by
      convert (((d⁻¹ : ℂ) • ContinuousLinearMap.id ℂ E).differentiable) using 1
      ext z
      simp [← Complex.ofReal_inv]
    apply (hG (d⁻¹ • z) ?_).comp z hmap.differentiableAt.differentiableWithinAt
    · intro y hy
      change d • (d⁻¹ • y) ∈ D
      simpa [smul_smul, hd0] using hy
    · change d • (d⁻¹ • z) ∈ D
      simpa [smul_smul, hd0] using hz
  · intro z hz
    have he : d⁻¹ • sectionMap a L z = L' (d⁻¹ • z) := by
      simp [L', sectionMap, smul_add, ← Complex.coe_smul, map_smul]
    have hz' : d⁻¹ • z ∈ L' ⁻¹' D' := by
      rw [hset]
      change d • (d⁻¹ • z) ∈ S₀
      simpa [smul_smul, hd0] using (show z ∈ S₀ from hz)
    change G (d⁻¹ • sectionMap a L z) = f z
    have hh := hGeq hz'
    change G (L' (d⁻¹ • z)) = g (d⁻¹ • z) at hh
    rw [he, hh]
    simp [g, smul_smul, hd0]
  · have hmain := weightedIntegral_dilate (μ := complexVolume E) hr' D H φ
    have heq : (fun z : E => H (d • z)) = G := by
      funext z
      simp [H, smul_smul, hd0]
    rw [heq] at hmain
    have hdim' : finrank ℝ E = 2 * k + finrank ℝ S := by
      rw [finrank_real_of_complex, finrank_real_of_complex]
      omega
    have hfactor : ENNReal.ofReal d ^ finrank ℝ E =
        (r : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal d ^ finrank ℝ S := by
      rw [hdim', pow_add]
      simp [d]
    change weightedIntegral (complexVolume E) D H φ ≤ _
    change weightedIntegral (complexVolume E) D H φ = _ at hmain
    change weightedIntegral (complexVolume E) D' G (fun z => φ (d • z)) ≤
      (C : ℝ≥0∞) * weightedIntegral (complexVolume S) (L' ⁻¹' D') g (fun z => φ (d • L' z)) at hGbound
    rw [hset, hφ] at hGbound
    calc
      _ = (ENNReal.ofReal d ^ finrank ℝ E) * weightedIntegral (complexVolume E) D' G (fun z => φ (d • z)) := hmain
      _ ≤ (ENNReal.ofReal d ^ finrank ℝ E) * ((C : ℝ≥0∞) * weightedIntegral (complexVolume S)
          ((fun z : S => d • z) ⁻¹' S₀) g (fun z => (φ ∘ sectionMap a L) (d • z))) :=
        by simpa only [mul_comm] using mul_le_mul_left hGbound (ENNReal.ofReal d ^ finrank ℝ E)
      _ = _ := by
        rw [hfactor, hsec]
        simp [g, d, mul_assoc, mul_left_comm, mul_comm]

end KahlerExtension
