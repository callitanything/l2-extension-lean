module

public import KahlerExtension.Foundations.Averages.KernelFamily

/-!
# Pointwise recovery on the open set

Use the upper semicontinuity and the disc means in Lemma 3.4(b).
Only the open set containing the base point is subject to the sign condition.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} {u : E → ℝ}
  {x : E} {K : ℕ → E → ℝ} {ρ : ℕ → ℝ}

/-- Let u ≥ 0 be measurable and locally integrable on `E`, and plurisubharmonic on the open set `U`.
At every point of `U` the averages of u with radii tending to zero converge to the value of u. -/
theorem slide_limit_psh
    (hu : LocallyIntegrable u μ) (hm : Measurable u) (h0 : ∀ z, 0 ≤ u z)
    (hU : IsOpen U) (hp : IsPSHOn (fun z => (u z : EReal)) U)
    (hr : Tendsto ρ atTop (𝓝 0)) (hK : ∀ n, IsAverageKernel μ (ρ n) (K n))
    (hx : x ∈ U) :
    Tendsto (fun n => slide μ u (K n) x) atTop (𝓝 (u x)) := by
  have hnear (b : ℝ) (hb : u x < b) :
      ∃ δ : ℝ, 0 < δ ∧ ball x δ ⊆ U ∩ {z | u z < b} := by
    have hlt : (u x : EReal) < (b : EReal) := by exact_mod_cast hb
    have hh := (upperSemicontinuousWithinAt_iff.mp (hp.1 x hx)) _ hlt
    rw [hU.nhdsWithin_eq hx] at hh
    have hn : U ∩ {z | u z < b} ∈ 𝓝 x := by
      apply inter_mem (hU.mem_nhds hx)
      filter_upwards [hh] with z hz
      exact_mod_cast hz
    exact Metric.mem_nhds_iff.mp hn
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨δ, hδ, hδsub⟩ := hnear (u x + 1) (by linarith)
    have hW : ball x δ ⊆ U := hδsub.trans inter_subset_left
    have hwBound (z : E) (hz : z ∈ ball x δ) : u z ∈ Icc (0 : ℝ) (u x + 1) :=
      ⟨h0 z, (hδsub hz).2.le⟩
    have hrsmall : ∀ᶠ n in atTop, ρ n < δ := hr.eventually (eventually_lt_nhds hδ)
    filter_upwards [hrsmall] with n hn
    obtain ⟨hρ, hk, hkc, hks, hk0, hki, hkrot⟩ := hK n
    have hball : closedBall x (ρ n) ⊆ ball x δ := closedBall_subset_ball hn
    have hlow := le_slide (μ := μ) isOpen_ball (hp.mono hW) hm hwBound hk hkc hks hk0 hki hkrot hρ hball
    exact lt_of_lt_of_le hl hlow
  · intro b hb
    let b' : ℝ := (u x + b) / 2
    have hb₁ : u x < b' := by dsimp [b']; linarith
    have hb₂ : b' < b := by dsimp [b']; linarith
    obtain ⟨δ, hδ, hδsub⟩ := hnear b' hb₁
    have hrsmall : ∀ᶠ n in atTop, ρ n < δ := hr.eventually (eventually_lt_nhds hδ)
    filter_upwards [hrsmall] with n hn
    obtain ⟨hρ, hk, hkc, hks, hk0, hki, hkrot⟩ := hK n
    have hball : closedBall x (ρ n) ⊆ ball x δ := closedBall_subset_ball hn
    have hbound (z : E) (hz : z ∈ closedBall x (ρ n)) : u z ∈ Icc (0 : ℝ) b' :=
      ⟨h0 z, (hδsub (hball hz)).2.le⟩
    have hhigh := slide_range (μ := μ) hu hk.continuous hkc hks hk0 hki hbound
    exact lt_of_le_of_lt hhigh.2 hb₂

end KahlerExtension
