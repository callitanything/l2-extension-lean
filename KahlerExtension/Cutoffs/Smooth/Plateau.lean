module

public import KahlerExtension.Cutoffs.Distance.Global

/-!
# A distance cutoff with a plateau

The profile for Lemma 3.1(a) equals one below radius R, vanishes from
radius 2R on, and has slope at most 1/R. A later convolution keeps the
plateau on a slightly smaller sublevel.
-/

@[expose] public section

noncomputable section

open Set Metric Topology Filter
open scoped NNReal

namespace KahlerExtension

variable {E : Type*} {D : Set E} {ρ : E → ℝ} {R : ℝ} {x y : E}

/-- Truncated linear profile with a plateau before smoothing. -/
def plateau (D : Set E) (ρ : E → ℝ) (R : ℝ) (x : E) : ℝ :=
  min 1 (2 * cutoff D ρ (2 * R) x)

/-- The plateau function takes values in [0, 1]. -/
theorem plateau_mem (D : Set E) (ρ : E → ℝ) (R : ℝ) (x : E) :
    plateau D ρ R x ∈ Icc (0 : ℝ) 1 := by
  unfold plateau
  exact ⟨le_min (by norm_num) (mul_nonneg (by norm_num) cutoff_nonneg), min_le_left _ _⟩

/-- If R > 0, the plateau function equals one at the points of D where ρ ≤ R. -/
theorem plateau_eq_one (hR : 0 < R) (hx : x ∈ D) (hle : ρ x ≤ R) :
    plateau D ρ R x = 1 := by
  rw [plateau, min_eq_left]
  rw [cutoff_of_mem hx]
  have hpos : 0 < 2 * R := by positivity
  have hb : ρ x / (2 * R) ≤ 1 / 2 := by
    apply (div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)).2
    linarith
  have hmax := le_max_right (0 : ℝ) (1 - ρ x / (2 * R))
  linarith

/-- If R > 0, for two points of D the values of the plateau function differ by at most |ρ x - ρ
y| / R. -/
theorem plateau_diff_le (hR : 0 < R) (hx : x ∈ D) (hy : y ∈ D) :
    |plateau D ρ R x - plateau D ρ R y| ≤ |ρ x - ρ y| / R := by
  have h1 := (LipschitzWith.id.const_min (1 : ℝ)).dist_le_mul
    (2 * cutoff D ρ (2 * R) x) (2 * cutoff D ρ (2 * R) y)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, id_eq] at h1
  have h2 := cutoff_diff_le (ρ := ρ) (show 0 < 2 * R by positivity) hx hy
  change |min 1 (2 * cutoff D ρ (2 * R) x) - min 1 (2 * cutoff D ρ (2 * R) y)| ≤ _
  calc
    _ ≤ |2 * cutoff D ρ (2 * R) x - 2 * cutoff D ρ (2 * R) y| := h1
    _ = 2 * |cutoff D ρ (2 * R) x - cutoff D ρ (2 * R) y| := by rw [← mul_sub, abs_mul]; norm_num
    _ ≤ 2 * (|ρ x - ρ y| / (2 * R)) := by gcongr
    _ = |ρ x - ρ y| / R := by ring

variable [MetricSpace E]

/-- If R > 0 and the sublevel ρ ≤ 2R in D is compact, it contains the closed support of the
plateau function. -/
theorem tsupport_plateau_subset (hR : 0 < R) (hc : IsCompact (D ∩ {z | ρ z ≤ 2 * R})) :
    tsupport (plateau D ρ R) ⊆ D ∩ {z | ρ z ≤ 2 * R} := by
  have hs : Function.support (plateau D ρ R) ⊆ Function.support (cutoff D ρ (2 * R)) := by
    intro z hz
    by_contra hn
    have hz0 : cutoff D ρ (2 * R) z = 0 := by simpa only [Function.mem_support, not_not] using hn
    apply hz
    simp [plateau, hz0]
  exact (closure_mono hs).trans (tsupport_cutoff_subset (by positivity) hc)

/-- If ρ is locally Lipschitz on the open set D and its sublevel ρ ≤ 2R in D is compact, the
plateau function is continuous on the whole space. -/
theorem continuous_plateau (hD : IsOpen D) (hρ : LocallyLipschitzOn D ρ)
    (hR : 0 < R) (hc : IsCompact (D ∩ {z | ρ z ≤ 2 * R})) :
    Continuous (plateau D ρ R) := by
  have h := (cutoff_locallyLipschitz hD hρ (show 0 < 2 * R by positivity) hc).continuous
  exact continuous_const.min (continuous_const.mul h)

end KahlerExtension
