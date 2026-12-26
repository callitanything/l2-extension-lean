module

public import KahlerExtension.Foundations.Plurisubharmonic.Local
public import KahlerExtension.Foundations.Plurisubharmonic.AddPSH
public import KahlerExtension.Foundations.Plurisubharmonic.TruncateWeight
public import KahlerExtension.Foundations.Plurisubharmonic.Decreasing

/-! # Plurisubharmonic barriers with poles on an omitted set -/

@[expose] public section
noncomputable section

open Set MeasureTheory Metric Filter Topology KahlerExtension
open scoped ENNReal

namespace OTConverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U W : Set E} {φ u : E → EReal}

/-- A sum on an open set, extended by minus infinity outside it. -/
def polarBarrier (W : Set E) (φ u : E → EReal) (z : E) : EReal :=
  by
    classical
    exact if z ∈ W then φ z + u z else ⊥

/-- A plurisubharmonic function bounded above on an open subset can be added to a pole function
and extended by minus infinity across the pole set. -/
theorem isPSHOn_polarBarrier (hU : IsOpen U) (hW : IsOpen W) (hWU : W ⊆ U)
    (hφ : IsPSHOn φ W) (hu : IsPSHOn u U)
    (hbound : ∃ M : ℝ, ∀ z ∈ W, φ z ≤ (M : EReal))
    (hpole : ∀ z ∈ U \ W, u z = ⊥) :
    IsPSHOn (polarBarrier W φ u) U := by
  classical
  let f := polarBarrier W φ u
  have htrunc (j : ℕ) : IsPSHOn (truncateWeight f j) U := by
    apply IsPSHOn.of_local hU
    intro x hx
    by_cases hxW : x ∈ W
    · have hs : IsPSHOn (fun z => φ z + u z) W := hφ.add (hu.mono hWU)
      refine ⟨W, hW, hxW, (hs.truncate j).congr ?_⟩
      intro z hz
      simp [truncateWeight, f, polarBarrier, hz]
    · obtain ⟨M, hM⟩ := hbound
      let T : ℝ := -(j : ℝ) - M - 1
      have hux : u x = ⊥ := hpole x ⟨hx, hxW⟩
      have huN : {z | u z < (T : EReal)} ∈ 𝓝 x := by
        have hh := hu.1 x hx (T : EReal) (by change u x < (T : EReal); rw [hux]; exact EReal.bot_lt_coe T)
        rwa [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)] at hh
      obtain ⟨V, hVN, hVo, hxV⟩ := _root_.mem_nhds_iff.mp huN
      refine ⟨V, hVo, hxV, (isPSHOn_const ((-(j : ℝ) : ℝ) : EReal) (EReal.coe_lt_top _) V).congr ?_⟩
      intro z hz
      have huz : u z < (T : EReal) := hVN hz
      have hfz : f z ≤ ((-(j : ℝ) : ℝ) : EReal) := by
        by_cases hzW : z ∈ W
        · by_cases hbot : φ z = ⊥
          · simp [f, polarBarrier, hzW, hbot]
          · have hsum := EReal.add_lt_add_of_lt_of_le huz (hM z hzW)
              hbot (EReal.coe_ne_top M)
            have hreal : T + M < -(j : ℝ) := by dsimp [T]; linarith
            have he : u z + φ z < ((-(j : ℝ) : ℝ) : EReal) :=
              hsum.trans (by exact_mod_cast hreal)
            simpa [f, polarBarrier, hzW, add_comm] using le_of_lt he
        · simp [f, polarBarrier, hzW]
      have hfz' : f z ≤ -(j : EReal) := by simpa using hfz
      simp [truncateWeight, max_eq_right hfz']
  apply isPSHOn_of_decreasing_limit htrunc
  · intro z hz i j hij
    simp only [truncateWeight]
    apply max_le_max_left
    exact_mod_cast (neg_le_neg (Nat.cast_le.mpr hij) : -(j : ℝ) ≤ -(i : ℝ))
  · intro z hz
    exact truncateWeight_tendsto f z

end OTConverse
