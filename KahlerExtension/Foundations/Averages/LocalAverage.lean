module

public import KahlerExtension.Foundations.Plurisubharmonic.Regular
public import KahlerExtension.Foundations.Plurisubharmonic.RealTruncate
public import KahlerExtension.Foundations.Plurisubharmonic.UpperCompact
public import KahlerExtension.Foundations.AffineSection.Volume

/-!
# Smooth approximations with prescribed local bounds

In Lemma 6.3 the first compact set may grow with the plane test.
Every upper bound on an open set is respected eventually on compact
subsets of it. This applies to several fixed cutoffs at once.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {S U : Set E} {u : E → ℝ}

/-- Let u be a nonnegative real plurisubharmonic function on an open set `U`, and let `S` be a
compact subset of `U`. There are smooth functions fₙ on `E` with a common upper bound on `S`, with
nonnegative Levi form and fₙ ≥ u on `S`, that converge to u at every point of `S`. If moreover u ≤ M
on an open set `V` and `F` is a compact subset of `V`, then fₙ ≤ M on `S` ∩ `F` for all large n. The
sequence does not depend on `F`, `V` and `M`. -/
theorem local_averages (hU : IsOpen U) (hu : IsPSHOn (fun z => (u z : EReal)) U)
    (h0 : ∀ z ∈ U, 0 ≤ u z)
    (hS : IsCompact S) (hs : S ⊆ U) :
    ∃ f : ℕ → E → ℝ, ∃ B : ℝ, (∀ n, ContDiff ℝ ∞ (f n) ∧
      (∀ z ∈ S, u z ≤ f n z ∧ f n z ≤ B ∧ ∀ v, 0 ≤ leviValue (f n) z v)) ∧
      (∀ F V : Set E, ∀ M : ℝ, IsCompact F → F ⊆ V → IsOpen V → (∀ z ∈ V, u z ≤ M) →
        ∀ᶠ n in atTop, ∀ z ∈ S ∩ F, f n z ≤ M) ∧
      ∀ z ∈ S, Tendsto (fun n => f n z) atTop (𝓝 (u z)) := by
  obtain ⟨A, hApos, hAbound⟩ := hu.compact_bound hS hs
  let U' : Set E := U ∩ {z | u z < A + 1}
  have hU' : IsOpen U' := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hlt : (u z : EReal) < ((A + 1 : ℝ) : EReal) := by exact_mod_cast hz.2
    have hh := (upperSemicontinuousWithinAt_iff.mp (hu.1 z hz.1)) _ hlt
    rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hz.1)] at hh
    apply mem_of_superset (inter_mem (hU.mem_nhds hz.1) hh)
    intro y hy
    exact ⟨hy.1, by exact_mod_cast hy.2⟩
  have hSU' : S ⊆ U' := by
    intro z hz
    refine ⟨hs hz, ?_⟩
    have hh : u z ≤ A := by exact_mod_cast hAbound z hz
    change u z < A + 1
    linarith
  have hpsh : IsPSHOn (fun z => (u z : EReal)) U' := hu.mono inter_subset_left
  have hbound : ∀ z ∈ U', (u z : EReal) ≤ ((A + 1 : ℝ) : EReal) := by
    intro z hz
    exact_mod_cast hz.2.le
  let g := realTruncation U' (fun z => (u z : EReal)) 0
  obtain ⟨C, hC⟩ := hpsh.realTruncation_bounded 0 hbound
  have hg : Measurable g := hpsh.realTruncation_measurable hU' 0
  have hgpsh : IsPSHOn (fun z => (g z : EReal)) U' := hpsh.realTruncation_psh 0
  have hgeq (z : E) (hz : z ∈ U') : g z = u z := by
    have hh := hpsh.realTruncation_eq 0 hz
    change (g z : EReal) = max (u z : EReal) (0 : EReal) at hh
    have hn : (0 : EReal) ≤ (u z : EReal) := by exact_mod_cast h0 z hz.1
    rw [max_eq_left hn] at hh
    exact_mod_cast hh
  obtain ⟨d₁, hd₁, hthick₁⟩ := hS.exists_thickening_subset_open hU' hSU'
  let d := d₁ / 4
  have hd : 0 < d := by dsimp [d]; positivity
  have hdsmall₁ : 2 * d < d₁ := by dsimp [d]; linarith
  let r : ℕ → ℝ := fun n => min d (((n : ℝ) + 1)⁻¹)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hrd (n : ℕ) : r n ≤ d := min_le_left _ _
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (hr n).le) (fun n => min_le_right _ _)
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hballS (n : ℕ) (z : E) (hz : z ∈ S) : closedBall z (2 * r n) ⊆ U' := by
    intro y hy
    apply hthick₁
    apply Metric.mem_thickening_iff.mpr
    exact ⟨z, hz, lt_of_le_of_lt (by simpa [mem_closedBall] using hy) (by nlinarith [hrd n])⟩
  have hex (n : ℕ) : ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
      (∀ x, closedBall x (2 * r n) ⊆ U' → g x ≤ f x ∧ ∀ v, 0 ≤ leviValue f x v) ∧
      (∀ x (M : ℝ), (∀ z ∈ closedBall x (r n), g z ≤ M) → f x ≤ M) :=
    hgpsh.exists_regularization (complexVolume E) hU' hg hC (hr n)
  choose f hfgen using hex
  refine ⟨f, A + 1, ?_, ?_, ?_⟩
  · intro n
    refine ⟨(hfgen n).1, ?_⟩
    · intro z hz
      have hlow := (hfgen n).2.1 z (hballS n z hz)
      refine ⟨?_, ?_, hlow.2⟩
      · simpa [hgeq z (hSU' hz)] using hlow.1
      · apply (hfgen n).2.2 z (A + 1)
        intro y hy
        have hyU' : y ∈ U' := hballS n z hz (closedBall_subset_closedBall (by linarith [hr n]) hy)
        rw [hgeq y hyU']
        exact hyU'.2.le
  · intro F V M hF hf hV hM
    obtain ⟨δ, hδ, hthick⟩ := hF.exists_thickening_subset_open hV hf
    filter_upwards [hr_lim.eventually (eventually_lt_nhds hδ)] with n hn
    intro z hz
    apply (hfgen n).2.2 z M
    intro y hy
    have hyU' : y ∈ U' := hballS n z hz.1 (closedBall_subset_closedBall (by linarith [hr n]) hy)
    rw [hgeq y hyU']
    apply hM y
    apply hthick
    exact Metric.mem_thickening_iff.mpr ⟨z, hz.2, lt_of_le_of_lt (mem_closedBall.mp hy) hn⟩
  · intro z hz
    apply tendsto_order.mpr
    constructor
    · intro l hl
      filter_upwards [] with n
      have hh := (hfgen n).2.1 z (hballS n z hz)
      rw [hgeq z (hSU' hz)] at hh
      linarith [hh.1]
    · intro b hb
      let b' := (u z + b) / 2
      have hb' : u z < b' := by dsimp [b']; linarith
      have hlt : (u z : EReal) < (b' : EReal) := by exact_mod_cast hb'
      have he := (upperSemicontinuousWithinAt_iff.mp (hu.1 z (hs hz))) _ hlt
      rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds (hs hz))] at he
      obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp he
      have hn := hr_lim.eventually (eventually_lt_nhds hδ)
      filter_upwards [hn] with n hn
      have hupper : f n z ≤ b' := by
        apply (hfgen n).2.2 z b'
        intro y hy
        have hyU' : y ∈ U' := hballS n z hz (closedBall_subset_closedBall (by linarith [hr n]) hy)
        rw [hgeq y hyU']
        have hmem : y ∈ ball z δ := by
          simp only [mem_ball, mem_closedBall] at *
          linarith
        have hh := hδsub hmem
        exact le_of_lt (by exact_mod_cast hh)
      dsimp [b'] at hupper
      linarith

end KahlerExtension
