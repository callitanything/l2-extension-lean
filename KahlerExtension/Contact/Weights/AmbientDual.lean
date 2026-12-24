module

public import KahlerExtension.Cutoffs.DirichletIntegral.DualDirection
public import KahlerExtension.Contact.Weights.PullDirectional
public import KahlerExtension.Contact.Weights.Dual
public import KahlerExtension.Contact.Weights.BoundedPair

/-!
# Directional control after integration over the planes

For a fixed two-plane in Lemma 6.3 the test may be any compactly
supported function on the original open set inside the smaller ball.
A scalar contraction does not change the constant.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D N F : Set E} {c s K : ℝ} {U : Set E} {u : E → ℝ}

/-- Let u ≥ 0 be plurisubharmonic on the open set `U ⊇ D`, let `N` be bounded and `F ⊆ U` compact.
If the mass tests hold with one set of constants on almost every translate of a complex two-plane
`P`, then u has the directional estimate `HasDualBound` on `N ∩ D` in every direction of `P`. -/
theorem hasDualBound_of_plane (P : Submodule ℂ E) (hd : Module.finrank ℂ P = 2)
    (hU : IsOpen U) (hu : IsPSHOn (fun z => (u z : EReal)) U)
    (h0 : ∀ z ∈ U, 0 ≤ u z) (hD : D ⊆ U)
    (hN : Bornology.IsBounded N) (hF : IsCompact F) (hFU : F ⊆ U)
    (hc : 0 < c) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (ht : ∀ᵐ y ∂complexVolume ↥(Pᗮ),
      let L := sectionMap y.val P.subtypeₗᵢ
      HasPlaneMassTests (L ⁻¹' D) (L ⁻¹' N) (L ⁻¹' F) c s K) {v : E} (hv : v ∈ P) :
    HasDualBound (N ∩ D) u v := by
  by_cases hv0 : v = 0
  · subst v
    refine ⟨0, le_rfl, ?_⟩
    intro φ hφ hdφ g hg hgc hgd
    simp
  · let a : P := ⟨‖v‖⁻¹ • v, P.smul_mem _ hv⟩
    have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have ha : ‖a‖ = 1 := by
      change ‖‖v‖⁻¹ • v‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hvnorm.le),
        inv_mul_cancel₀ (ne_of_gt hvnorm)]
    obtain ⟨ξ, M, H, hξ⟩ := exists_weight_window hU hu hF hFU
    let A : ℝ := (s * K / c) * (4 * (M ^ 2 * H))
    have hA : 0 ≤ A := by
      have hH : 0 ≤ H := hξ.2.2.2.2.2.2.2.1
      dsimp [A]
      positivity
    obtain ⟨C, hC, hbound⟩ := integrate_section_bounds P hN hξ.2.1 hA
    have hunit : HasDualBound (N ∩ D) u (a : E) := by
      refine ⟨C + 1, by linarith, ?_⟩
      intro φ hφ hdφ g hg hgc hgd
      have hi := psh_pair_integrable (μ := complexVolume E) hU hu h0 hφ.continuous hg hgc
        (hgd.trans (inter_subset_right.trans hD)) (a : E)
      have hg2 : Integrable (fun z : E => g z ^ 2) (complexVolume E) := by
        have hc : HasCompactSupport (fun z : E => g z ^ 2) := by
          have he : (fun z : E => g z ^ 2) = g * g := by
            funext z
            simp [pow_two]
          rw [he]
          exact hgc.mul_right
        exact (hg.continuous.pow 2).integrable_of_hasCompactSupport hc
      have hslice : ∀ᵐ y ∂complexVolume ↥(Pᗮ),
          |(∫ z : P, (φ (u (sectionMap y.val P.subtypeₗᵢ z)) *
            fderiv ℝ g (sectionMap y.val P.subtypeₗᵢ z) (a : E)) ∂complexVolume P)| ≤
            A * (complexVolume P).real (sectionMap y.val P.subtypeₗᵢ ⁻¹' tsupport ξ) + 2 +
              ∫ z : P, g (sectionMap y.val P.subtypeₗᵢ z) ^ 2 ∂complexVolume P := by
        filter_upwards [ht] with y hy
        exact section_directional_bound P y hd a ha hU hu h0 hD hF hc hs hK hξ
          hg hgc hgd hφ hdφ hy
      have hh := hbound (fun z => φ (u z) * fderiv ℝ g z (a : E))
        (fun z => g z ^ 2) hi hg2 (fun z => sq_nonneg (g z))
        (fun z hz => by
          have hnot : z ∉ tsupport g := fun hz' => hz (hgd hz').1
          simp [fderiv_of_notMem_tsupport ℝ hnot]) hslice
      refine ⟨hi, ?_⟩
      have hpos : 0 ≤ ∫ z, g z ^ 2 ∂complexVolume E := integral_nonneg (fun z => sq_nonneg (g z))
      nlinarith
    have heq : ‖v‖ • (a : E) = v := by
      change ‖v‖ • (‖v‖⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hvnorm), one_smul]
    rw [← heq]
    exact hunit.smul ‖v‖

end KahlerExtension
