module

public import KahlerExtension.Foundations.Plurisubharmonic.UpperCompact
public import KahlerExtension.Foundations.Plurisubharmonic.MeanBound

/-! # A boundary upper bound controls the center of a disc -/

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
  obtain ⟨N₀, _, hN₀⟩ := hψ.compact_bound hC hCG
  let N := max N₀ M
  have hNM : M ≤ N := le_max_right _ _
  have hN (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) : (u (x + ζ • v) : EReal) ≤ N := by
    have hh := hN₀ (x + ζ • v) ⟨ζ, by simpa [mem_closedBall, dist_zero_right] using hζ, rfl⟩
    exact hh.trans (by exact_mod_cast le_max_left N₀ M)
  have hmean := hψ.2.2 x v hd N hN
  have hlow : ENNReal.ofReal (N - M) ≤
      ∫⁻ ζ : Circle, deficit N (fun z => (u z : EReal)) (x + (ζ : ℂ) • v) ∂circleLaw := by
    calc
      ENNReal.ofReal (N - M) = ∫⁻ _ : Circle, ENNReal.ofReal (N - M) ∂circleLaw := by simp
      _ ≤ _ := by
        apply lintegral_mono
        intro ζ
        simp only [deficit, ← EReal.coe_sub, EReal.real_coe_toENNReal]
        exact ENNReal.ofReal_le_ofReal (by linarith [hb ζ])
  have hcenter : ENNReal.ofReal (N - M) ≤ ENNReal.ofReal (N - u x) := by
    simpa [deficit, ← EReal.coe_sub] using hlow.trans hmean
  have hxN : u x ≤ N := by
    have hh := hN 0 (by simp)
    simpa using (EReal.coe_le_coe_iff.mp hh)
  have hh := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hxN)).mp hcenter
  linarith

end OTConverse
