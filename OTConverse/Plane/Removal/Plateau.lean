module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import KahlerExtension.Foundations.AffineSection.Volume

/-! # Smooth cutoffs equal to one near a compact set -/

public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace OTConverse

/-- A compact set in an open subset of the plane has a smooth compactly supported cutoff that is
one on an open neighborhood of the set. -/
theorem exists_compact_plateau {K B : Set ℂ} (hK : IsCompact K) (hB : IsOpen B) (hKB : K ⊆ B) :
    ∃ θ : ℂ → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ B ∧
      (∀ z, θ z ∈ Icc (0 : ℝ) 1) ∧
      ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ EqOn θ (fun _ => 1) V := by
  obtain ⟨U, hUo, hKU, hUB, hUc⟩ := exists_open_between_and_isCompact_closure hK hB hKB
  obtain ⟨V, hVo, hKV, hVU, _⟩ := exists_open_between_and_isCompact_closure hK hUo hKU
  obtain ⟨θ, hθ, hθrange, hθsupp, hθone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hUo isClosed_closure hVU
  refine ⟨θ, hθ, ?_, ?_, ?_, V, hVo, hKV, ?_⟩
  · change IsCompact (closure (Function.support θ))
    rwa [hθsupp]
  · change closure (Function.support θ) ⊆ B
    rwa [hθsupp]
  · intro z
    exact hθrange (mem_range_self z)
  · intro z hz
    exact (hθone z).mp (subset_closure hz)

end OTConverse
