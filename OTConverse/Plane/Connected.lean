module

public import OTConverse.Plane.Removal.WeakCR
public import KahlerExtension.Foundations.Weak.ConnectedIdentity
public import KahlerExtension.Foundations.Weak.Weyl

/-!
# A polar set does not separate a planar domain

A separation would give a bounded locally constant function that
extends holomorphically across the omitted set. The identity theorem
rules this out.
-/

public section

noncomputable section

open Set MeasureTheory Filter Topology KahlerExtension
open scoped ENNReal

namespace OTConverse

variable {B D : Set ℂ}

/-- A relatively closed polar subset of a planar open set has dense complement. -/
theorem dense_of_polar (hB : IsOpen B) (hp : IsPluripolar (B \ D)) :
    B ⊆ closure (B ∩ D) := by
  have hnull : complexVolume ℂ (B \ closure (B ∩ D)) = 0 :=
    measure_mono_null (t := B \ D) (fun _ hx => ⟨hx.1, fun hd => hx.2 (subset_closure ⟨hx.1, hd⟩)⟩)
      (hp.null _)
  exact sdiff_eq_empty.mp ((hB.sdiff isClosed_closure).eq_empty_of_measure_zero hnull)

/-- A holomorphic function in a planar open set with a relatively closed
polar subset removed extends if locally square integrable up to that subset. -/
theorem extend_of_polar {f : ℂ → ℂ} (hD : IsOpen D) (hB : IsOpen B)
    (hp : IsPluripolar (B \ D)) (hf : DifferentiableOn ℂ f (B ∩ D))
    (hi : SquareIntegrableUpTo (complexVolume ℂ) D B f) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F B ∧ EqOn F f (B ∩ D) := by
  obtain ⟨F, hF, he⟩ := (weakCR_polar_proof hD hB hp hf hi).holomorphic_representative hB
  have hme : F =ᵐ[(complexVolume ℂ).restrict (B ∩ D)] f := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left he,
      ae_restrict_mem (μ := complexVolume ℂ) (hB.inter hD).measurableSet] with z hz hz'
    exact hz.symm.trans (indicator_of_mem hz' _)
  exact ⟨F, hF, Measure.eqOn_open_of_ae_eq hme (hB.inter hD)
    (hF.continuousOn.mono inter_subset_left) hf.continuousOn⟩

/-- Removing a relatively closed polar set from a connected planar open
set does not disconnect it. -/
theorem preconnected_of_polar (hD : IsOpen D) (hB : IsOpen B)
    (hc : IsPreconnected B) (hp : IsPluripolar (B \ D)) :
    IsPreconnected (B ∩ D) := by
  intro U V hU hV hs hu hv
  by_contra hn
  let f : ℂ → ℂ := U.indicator (fun _ => 1)
  have hfu (z : ℂ) (hz : z ∈ U) : f z = 1 := indicator_of_mem hz _
  have hfv (z : ℂ) (hz : z ∈ B ∩ D) (hzv : z ∈ V) : f z = 0 :=
    indicator_of_notMem (fun hzu => hn ⟨z, hz, hzu, hzv⟩) _
  have hf : DifferentiableOn ℂ f (B ∩ D) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    rcases hs hz with hzU | hzV
    · apply (differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq
      filter_upwards [hU.mem_nhds hzU] with w hw
      exact hfu w hw
    · apply (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq
      filter_upwards [((hB.inter hD).inter hV).mem_nhds ⟨hz, hzV⟩] with w hw
      exact hfv w hw.1 hw.2
  have hi : SquareIntegrableUpTo (complexVolume ℂ) D B f := by
    intro K hK _
    refine lt_of_le_of_lt (b := ∫⁻ _ in K ∩ D, (1 : ℝ≥0∞) ∂complexVolume ℂ)
      (lintegral_mono ?_) ?_
    · intro z
      by_cases hz : z ∈ U <;> simp [f, hz]
    · simpa using (measure_mono (inter_subset_left (s := K) (t := D))).trans_lt
        (hK.measure_lt_top (μ := complexVolume ℂ))
  obtain ⟨F, hF, he⟩ := extend_of_polar hD hB hp hf hi
  have he' := eqOn_of_agreement_open hB hc hF (differentiableOn_const (1 : ℂ))
    ((hB.inter hD).inter hU) hu (inter_subset_left.trans inter_subset_left)
    (fun z hz => (he hz.1).trans (hfu z hz.2))
  obtain ⟨z, hz, hzV⟩ := hv
  exact zero_ne_one ((hfv z hz hzV).symm.trans ((he hz).symm.trans (he' hz.1)))

end OTConverse
