module

public import KahlerExtension.Foundations.Plurisubharmonic.Regular
public import KahlerExtension.Foundations.Plurisubharmonic.RealTruncate
public import KahlerExtension.Foundations.AffineSection.Volume

/-!
# Smoothing on two compact sets

For Lemma 6.1 the lower bound is pointwise at finite values,
while the upper bound at poles is uniform on a prescribed compact set.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {U S K : Set E} {ψ : E → EReal} {M : ℝ}

/-- Let ψ ≤ M be plurisubharmonic on the open set `U`, and let `S` ⊆ `U` and `K` ⊆ `S` be compact
with ψ = -∞ on `K`. For every b > 0 there is a smooth function f with f ≤ M, f ≥ ψ at finite values
of ψ, and nonnegative Levi form on `S`, and with f ≤ M - 2b on `K`. -/
theorem IsPSHOn.regular_pole (h : IsPSHOn ψ U) (hU : IsOpen U) (hM : ∀ z ∈ U, ψ z ≤ (M : EReal))
    (hS : IsCompact S) (hs : S ⊆ U) (hK : IsCompact K) (hk : K ⊆ S)
    (hp : ∀ z ∈ K, ψ z = ⊥) {b : ℝ} (hb : 0 < b) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
      (∀ z ∈ S, f z ≤ M ∧ (ψ z ≠ ⊥ → (ψ z).toReal ≤ f z) ∧
        ∀ v, 0 ≤ leviValue f z v) ∧
      (∀ z ∈ K, f z ≤ M - 2 * b) := by
  let V : Set E := U ∩ {z | ψ z < ((M - 2 * b : ℝ) : EReal)}
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hh := (upperSemicontinuousWithinAt_iff.mp (h.1 z hz.1)) _ hz.2
    rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hz.1)] at hh
    exact inter_mem (hU.mem_nhds hz.1) hh
  have hKV : K ⊆ V := by
    intro z hz
    refine ⟨hs (hk hz), ?_⟩
    change ψ z < ((M - 2 * b : ℝ) : EReal)
    rw [hp z hz]
    exact EReal.bot_lt_coe _
  obtain ⟨d₁, hd₁, hSbound⟩ := hS.exists_thickening_subset_open hU hs
  obtain ⟨d₂, hd₂, hKbound⟩ := hK.exists_thickening_subset_open hV hKV
  let r : ℝ := min d₁ d₂ / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : 2 * r < d₁ := by dsimp [r]; have := min_le_left d₁ d₂; linarith
  have hr₂ : r < d₂ := by dsimp [r]; have := min_le_right d₁ d₂; linarith
  have hballS (z : E) (hz : z ∈ S) : closedBall z (2 * r) ⊆ U := by
    intro y hy
    apply hSbound
    apply Metric.mem_thickening_iff.mpr
    exact ⟨z, hz, lt_of_le_of_lt (by simpa [mem_closedBall] using hy) hr₁⟩
  have hballK (z : E) (hz : z ∈ K) : closedBall z r ⊆ V := by
    intro y hy
    apply hKbound
    apply Metric.mem_thickening_iff.mpr
    exact ⟨z, hz, lt_of_le_of_lt (by simpa [mem_closedBall] using hy) hr₂⟩
  let t : E → ℝ := realTruncation U ψ (M - 3 * b)
  obtain ⟨C, hC⟩ := h.realTruncation_bounded (M - 3 * b) hM
  have htm : Measurable t := h.realTruncation_measurable hU _
  have htpsh : IsPSHOn (fun z => (t z : EReal)) U := h.realTruncation_psh _
  obtain ⟨f, hf, hbelow, habove⟩ := htpsh.exists_regularization (complexVolume E) hU htm hC hr
  refine ⟨f, hf, ?_, ?_⟩
  · intro z hz
    have hreg := hbelow z (hballS z hz)
    refine ⟨habove z M ?_, ?_, hreg.2⟩
    · intro y hy
      have hyU : y ∈ U := hballS z hz (closedBall_subset_closedBall (by linarith) hy)
      exact h.realTruncation_le hyU (hM y hyU) (by linarith)
    · intro hzfin
      have hle : ψ z ≤ (t z : EReal) := by
        change ψ z ≤ (realTruncation U ψ (M - 3 * b) z : EReal)
        rw [h.realTruncation_eq _ (hs hz)]
        exact le_max_left _ _
      have hh := EReal.toReal_le_toReal hle hzfin (by simp)
      simpa using hh.trans hreg.1
  · intro z hz
    apply habove z (M - 2 * b)
    intro y hy
    have hyV := hballK z hz hy
    exact h.realTruncation_le hyV.1 (le_of_lt hyV.2) (by linarith)

end KahlerExtension
