module

public import KahlerExtension.Foundations.Averages.LocalAverage
public import KahlerExtension.Foundations.Plurisubharmonic.AddPSH
public import KahlerExtension.Foundations.Levi.LeviRules

/-!
# Separating two sublevels of a plurisubharmonic exhaustion

Smooth the exhaustion on a fixed compact. Each sublevel used in
the proof of Lemma 2.3 has a margin of one quarter on both sides.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E} {u : E → ℝ}

/-- Let `u` be plurisubharmonic on the open set `D` with compact sublevel sets in `D`, and let `c`
be real. There is a smooth function `v` on the whole space with `v ≤ -1/4` where `u ≤ c`,
`v ≥ 1/4` where `c + 1 ≤ u ≤ c + 2`, and nonnegative Levi form where `u ≤ c + 2`. -/
theorem smooth_sublevel_separator (hD : IsOpen D)
    (hpsh : IsPSHOn (fun z => (u z : EReal)) D)
    (hc : ∀ t : ℝ, IsCompact {z ∈ D | u z ≤ t}) (c : ℝ) :
    ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧
      (∀ z ∈ D, u z ≤ c → v z ≤ -(1/4 : ℝ)) ∧
      (∀ z ∈ D, c + 1 ≤ u z → u z ≤ c + 2 → (1/4 : ℝ) ≤ v z) ∧
      ∀ z ∈ D, u z ≤ c + 2 → ∀ w, 0 ≤ leviValue v z w := by
  let w : E → ℝ := fun z => max (u z - c) 0
  let S : Set E := {z ∈ D | u z ≤ c + 2}
  let F : Set E := {z ∈ D | u z ≤ c}
  let V : Set E := {z ∈ D | u z < c + 1 / 4}
  have hshift : IsPSHOn (fun z => ((u z - c : ℝ) : EReal)) D := by
    have hh := hpsh.add (isPSHOn_const ((-c : ℝ) : EReal) (EReal.coe_lt_top _) D)
    simpa only [Pi.add_apply, ← EReal.coe_add, sub_eq_add_neg] using hh
  have hw : IsPSHOn (fun z => (w z : EReal)) D := by
    have hh := hshift.sup (isPSHOn_const (0 : EReal) (by simp) D)
    apply hh.congr
    intro z hz
    change max ((u z - c : ℝ) : EReal) 0 = (max (u z - c) 0 : ℝ)
    by_cases hh : u z - c ≤ 0
    · have hhE : ((u z - c : ℝ) : EReal) ≤ 0 := by exact_mod_cast hh
      rw [max_eq_right hhE, max_eq_right hh]
      rfl
    · have hh' : 0 ≤ u z - c := le_of_not_ge hh
      have hhE : (0 : EReal) ≤ ((u z - c : ℝ) : EReal) := by exact_mod_cast hh'
      rw [max_eq_left hhE, max_eq_left hh']
  have hS : IsCompact S := hc (c + 2)
  have hF : IsCompact F := hc c
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hzE : (u z : EReal) < ((c + 1 / 4 : ℝ) : EReal) := by exact_mod_cast hz.2
    have hucont := hpsh.1 z hz.1 ((c + 1 / 4 : ℝ) : EReal) hzE
    rw [nhdsWithin_eq_nhds.mpr (hD.mem_nhds hz.1)] at hucont
    filter_upwards [hD.mem_nhds hz.1, hucont] with y hy hy'
    exact ⟨hy, by exact_mod_cast hy'⟩
  have hFV : F ⊆ V := by intro z hz; exact ⟨hz.1, by linarith [hz.2]⟩
  have hwV (z : E) (hz : z ∈ V) : w z ≤ 1 / 4 := by
    dsimp [w]
    apply max_le <;> linarith [hz.2]
  obtain ⟨f, B, hf, hbound, hlim⟩ := local_averages hD hw (fun z hz => le_max_right _ _) hS (fun z hz => hz.1)
  have hevent := hbound F V (1 / 4) hF hFV hV hwV
  obtain ⟨n, hn⟩ := hevent.exists
  let v : E → ℝ := fun z => f n z - 1 / 2
  have hv : ContDiff ℝ ∞ v := (hf n).1.sub contDiff_const
  have hlev (z : E) (hz : z ∈ S) (a : E) : leviValue v z a = leviValue (f n) z a := by
    have hh := leviValue_add (p := z) ((hf n).1.of_le (by simp)).contDiffAt
      ((contDiff_const : ContDiff ℝ 2 (fun _ : E => -(1 / 2 : ℝ))).contDiffAt) a
    have hzero : leviValue (fun _ : E => -(1 / 2 : ℝ)) z a = 0 := by simp [leviValue, secondReal]
    change leviValue (fun z => f n z - 1 / 2) z a = _
    simpa only [sub_eq_add_neg, hzero, add_zero] using hh
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · intro z hz hzc
    have hzF : z ∈ F := ⟨hz, hzc⟩
    have hzS : z ∈ S := ⟨hz, by linarith⟩
    have hh := hn z ⟨hzS, hzF⟩
    dsimp [v]; linarith
  · intro z hz hz1 hz2
    have hzS : z ∈ S := ⟨hz, hz2⟩
    have hh := ((hf n).2 z hzS).1
    have hwz : 1 ≤ w z := by dsimp [w]; linarith [le_max_left (u z - c) 0]
    dsimp [v]; linarith
  · intro z hz hz2 a
    rw [hlev z ⟨hz, hz2⟩ a]
    exact ((hf n).2 z ⟨hz, hz2⟩).2.2 a

end KahlerExtension
