module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Distance cutoffs

A Lipschitz profile for Lemma 3.1(b) of the manuscript. The distance from a base
point is given on the open domain. Compactness of its sublevels and local
Lipschitz continuity in the ambient metric are explicit inputs.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace KahlerExtension

variable {E : Type*} {D : Set E} {ρ : E → ℝ} {R : ℝ} {x y : E}

/-- The positive part of one minus the scaled distance, extended by zero. -/
def cutoff (D : Set E) (ρ : E → ℝ) (R : ℝ) : E → ℝ :=
  D.indicator (fun x => max 0 (1 - ρ x / R))

/-- On D the cutoff equals max (0, 1 - ρ / R). -/
theorem cutoff_of_mem (hx : x ∈ D) :
    cutoff D ρ R x = max 0 (1 - ρ x / R) := by
  simp [cutoff, hx]

/-- The cutoff vanishes outside D. -/
theorem cutoff_of_notMem (hx : x ∉ D) : cutoff D ρ R x = 0 := by
  simp [cutoff, hx]

/-- The cutoff is nonnegative everywhere. -/
theorem cutoff_nonneg : 0 ≤ cutoff D ρ R x := by
  by_cases hx : x ∈ D
  · simp [cutoff_of_mem hx]
  · simp [cutoff_of_notMem hx]

/-- If ρ ≥ 0 on D and R > 0, the cutoff is at most one everywhere. -/
theorem cutoff_le_one (hρ : ∀ z ∈ D, 0 ≤ ρ z) (hR : 0 < R) :
    cutoff D ρ R x ≤ 1 := by
  by_cases hx : x ∈ D
  · rw [cutoff_of_mem hx]
    exact max_le (by norm_num) (by have := div_nonneg (hρ x hx) (le_of_lt hR); linarith)
  · simp [cutoff_of_notMem hx]

/-- If R > 0, for two points of D the values of the cutoff differ by at most |ρ x - ρ y| / R. -/
theorem cutoff_diff_le (hR : 0 < R) (hx : x ∈ D) (hy : y ∈ D) :
    |cutoff D ρ R x - cutoff D ρ R y| ≤ |ρ x - ρ y| / R := by
  rw [cutoff_of_mem hx, cutoff_of_mem hy]
  have h := (LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul (1 - ρ x / R) (1 - ρ y / R)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  simp only [id_eq] at h
  calc
    |max 0 (1 - ρ x / R) - max 0 (1 - ρ y / R)| ≤
        |1 - ρ x / R - (1 - ρ y / R)| := h
    _ = |ρ x - ρ y| / R := by
      rw [show 1 - ρ x / R - (1 - ρ y / R) = -((ρ x - ρ y) / R) by ring]
      rw [abs_neg, abs_div, abs_of_pos hR]

/-- As R → ∞ the cutoffs converge pointwise to the indicator function of D. -/
theorem tendsto_cutoff (D : Set E) (ρ : E → ℝ) (x : E) :
    Tendsto (fun R : ℝ => cutoff D ρ R x) atTop (𝓝 (D.indicator (fun _ => (1 : ℝ)) x)) := by
  by_cases hx : x ∈ D
  · simp only [cutoff_of_mem hx, indicator_of_mem hx]
    have h : Tendsto (fun R : ℝ => 1 - ρ x / R) atTop (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := ρ x)).div_atTop tendsto_id)
    simpa using (tendsto_const_nhds (x := (0 : ℝ))).max h
  · simp only [cutoff_of_notMem hx, indicator_of_notMem hx]
    exact tendsto_const_nhds

variable [MetricSpace E]

/-- If R > 0 and the sublevel ρ ≤ R in D is compact, it contains the closed support of the
cutoff. -/
theorem tsupport_cutoff_subset (hR : 0 < R) (hc : IsCompact (D ∩ {z | ρ z ≤ R})) :
    tsupport (cutoff D ρ R) ⊆ D ∩ {z | ρ z ≤ R} := by
  apply closure_minimal _ hc.isClosed
  intro z hz
  by_contra hn
  have hz0 : cutoff D ρ R z = 0 := by
    by_cases hzD : z ∈ D
    · rw [cutoff_of_mem hzD, max_eq_left]
      have : R < ρ z := lt_of_not_ge (fun h => hn ⟨hzD, h⟩)
      exact sub_nonpos.mpr ((one_le_div hR).2 (le_of_lt this))
    · exact cutoff_of_notMem hzD
  exact hz hz0

/-- If R > 0 and the sublevel ρ ≤ R in D is compact, the cutoff has compact support. -/
theorem cutoff_hasCompactSupport (hR : 0 < R) (hc : IsCompact (D ∩ {z | ρ z ≤ R})) :
    HasCompactSupport (cutoff D ρ R) := by
  exact hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_cutoff_subset hR hc)

/-- If R > 0 and the sublevel ρ ≤ R in D is compact, the cutoff vanishes on a neighborhood of
every point outside D. -/
theorem cutoff_eventually_zero (hR : 0 < R) (hc : IsCompact (D ∩ {z | ρ z ≤ R})) (hx : x ∉ D) :
    cutoff D ρ R =ᶠ[𝓝 x] 0 := by
  have h : x ∉ tsupport (cutoff D ρ R) := fun hxS => hx (tsupport_cutoff_subset hR hc hxS).1
  filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h] with z hz
  exact image_eq_zero_of_notMem_tsupport hz

/-- If ρ is locally Lipschitz on the open set D and its sublevel ρ ≤ R in D is compact, the
cutoff is locally Lipschitz on the whole space. -/
theorem cutoff_locallyLipschitz (hD : IsOpen D) (hρ : LocallyLipschitzOn D ρ)
    (hR : 0 < R) (hc : IsCompact (D ∩ {z | ρ z ≤ R})) :
    LocallyLipschitz (cutoff D ρ R) := by
  intro z
  by_cases hz : z ∈ D
  · obtain ⟨K, t, ht, hKt⟩ := hρ hz
    have ht' : t ∈ 𝓝 z := by rwa [hD.nhdsWithin_eq hz] at ht
    let k : ℝ≥0 := ⟨R⁻¹, inv_nonneg.mpr (le_of_lt hR)⟩
    refine ⟨K * k, t ∩ D,
      inter_mem ht' (hD.mem_nhds hz), ?_⟩
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro a ha b hb
    have h := (lipschitzOnWith_iff_dist_le_mul.mp hKt) a ha.1 b hb.1
    have hd := cutoff_diff_le (ρ := ρ) hR ha.2 hb.2
    rw [Real.dist_eq] at h ⊢
    calc
      |cutoff D ρ R a - cutoff D ρ R b| ≤ |ρ a - ρ b| / R := hd
      _ ≤ (K : ℝ) * dist a b / R := div_le_div_of_nonneg_right h (le_of_lt hR)
      _ = ((K * k : ℝ≥0) : ℝ) * dist a b := by
        rw [NNReal.coe_mul]
        change (K : ℝ) * dist a b / R = (K : ℝ) * R⁻¹ * dist a b
        ring
  · have he := cutoff_eventually_zero hR hc hz
    obtain ⟨t, ht, ht0⟩ := Filter.eventually_iff_exists_mem.mp he
    refine ⟨0, t, ht, ?_⟩
    intro a ha b hb
    rw [ht0 a ha, ht0 b hb]
    simp

end KahlerExtension
