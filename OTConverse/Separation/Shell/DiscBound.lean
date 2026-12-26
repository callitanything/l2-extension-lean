module

public import OTConverse.Basic.Plurisubharmonic

/-!
# A boundary upper bound controls the center of a disc

The shell argument uses real-valued plurisubharmonic functions. Compactness
of the disc supplies the auxiliary bound for `psh_disc_center_le_of_bound`.
-/

public section
noncomputable section

open Metric Set MeasureTheory Filter Topology KahlerExtension
open scoped ENNReal

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A real plurisubharmonic function at the center of a closed disc is bounded by any upper bound
on its boundary circle. -/
theorem psh_disc_center_le {G : Set E} {u : E → ℝ}
    (hψ : IsPSHOn (fun z => (u z : EReal)) G) {x v : E}
    (hd : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → x + ζ • v ∈ G) {M : ℝ}
    (hb : ∀ ζ : Circle, u (x + (ζ : ℂ) • v) ≤ M) : u x ≤ M := by
  let C : Set E := (fun ζ : ℂ => x + ζ • v) '' closedBall 0 1
  have hC : IsCompact C := (isCompact_closedBall (0 : ℂ) 1).image (by fun_prop)
  have hCG : C ⊆ G := by
    rintro z ⟨ζ, hζ, rfl⟩
    exact hd ζ (by simpa [mem_closedBall, dist_zero_right] using hζ)
  obtain ⟨N, _, hN⟩ := hψ.compact_bound hC hCG
  apply EReal.coe_le_coe_iff.mp
  apply psh_disc_center_le_of_bound hψ hd (M := N)
  · exact fun ζ hζ => hN _ ⟨ζ, by simpa using hζ, rfl⟩
  · exact fun ζ => EReal.coe_le_coe_iff.mpr (hb ζ)

end OTConverse
