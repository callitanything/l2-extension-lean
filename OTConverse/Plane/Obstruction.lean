module

public import KahlerExtension.Foundations.Pluripolar.DeepPoles
public import OTConverse.Plane.Obstruction.Continuation
public import OTConverse.Plane.Obstruction.KernelMeasure
public import OTConverse.Plane.Cauchy
public import KahlerExtension.Foundations.AffineSection.Volume
public import KahlerExtension.Foundations.ExtensionEstimate

/-!
# Detecting polar sets by holomorphic continuation

The one-variable obstruction for Theorem 3.4 of the converse theorem. Continuation is
required to agree with the data only on a nonempty open patch.
-/

public section

noncomputable section

open Metric Set Filter Topology MeasureTheory
open scoped ENNReal
open KahlerExtension

namespace OTConverse

/-- If every square-integrable holomorphic function on a bounded open planar set continues
from an open patch to a connected open set, each compact subset of the latter that misses
the original open set is polar. -/
theorem polar_of_continuation {U V W K : Set ℂ}
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hV : IsOpen V) (hc : IsConnected V)
    (hW : IsOpen W) (hw : W.Nonempty) (hWU : W ⊆ U) (hWV : W ⊆ V)
    (hK : IsCompact K) (hKV : K ⊆ V) (hd : Disjoint K U)
    (he : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
      weightedIntegral (complexVolume ℂ) U f (fun _ => 0) < ∞ →
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F V ∧ EqOn F f W) :
    IsPluripolar K := by
  by_contra hn
  obtain ⟨μ, C, hμ, hpot⟩ := exists_bounded_log_potential hK hn
  let : IsProbabilityMeasure μ := hμ
  obtain ⟨f, hf, hfi, hnex⟩ := exists_cauchy hK μ hpot
  -- Use the overlap with the domain of the Cauchy data as the initial patch.
  have hne : (W ∩ U).Nonempty := hw.mono (subset_inter Subset.rfl hWU)
  apply no_continuation_of_nonextendable hb hV hc (hW.inter hU) hne
    (inter_subset_left.trans hWV) hK.isClosed hKV ?_ hf (hfi U hb) hnex
  · intro g hg hi
    obtain ⟨G, hG, heq⟩ := he g hg hi
    exact ⟨G, hG, heq.mono inter_subset_left⟩
  · intro z hzU hzK
    exact (Set.disjoint_left.mp hd) hzK hzU

end OTConverse
