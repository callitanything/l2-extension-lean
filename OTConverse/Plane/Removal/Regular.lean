module

public import KahlerExtension.Foundations.Pluripolar.PoleRegular
public import KahlerExtension.Foundations.Pluripolar.NullPole
public import KahlerExtension.Foundations.Levi.LeviRules
public import KahlerExtension.Foundations.Plurisubharmonic.RealTruncate
public import KahlerExtension.Foundations.AffineSection.Volume

/-!
# Smoothing on two compact sets

The smaller compact set contains the poles where the smooth functions must stay negative. On
the larger compact set all approximations have common upper and lower bounds and converge to
zero wherever the original potential is finite.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

open KahlerExtension

namespace OTConverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {U S K : Set E} {ψ : E → EReal} {M : ℝ}

/-- Let ψ ≤ M be plurisubharmonic on the open set `U`, and let `S` ⊆ `U` and `K` ⊆ `S` be compact
with ψ = -∞ on `K`. For every b > 0 there is a smooth function f with f ≤ M, f ≥ ψ at finite values
of ψ, and nonnegative Levi form on `S`, and with f ≤ M - 2b on `K` and f ≥ M - 3b on `S`. -/
theorem regular_pole_bounded (h : IsPSHOn ψ U) (hU : IsOpen U) (hM : ∀ z ∈ U, ψ z ≤ (M : EReal))
    (hS : IsCompact S) (hs : S ⊆ U) (hK : IsCompact K) (hk : K ⊆ S)
    (hp : ∀ z ∈ K, ψ z = ⊥) {b : ℝ} (hb : 0 < b) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
      (∀ z ∈ S, (M - 3 * b) ≤ f z ∧ f z ≤ M ∧ (ψ z ≠ ⊥ → (ψ z).toReal ≤ f z) ∧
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
    refine ⟨?_, habove z M ?_, ?_, hreg.2⟩
    · have hlo : ((M - 3 * b : ℝ) : EReal) ≤ (t z : EReal) := by
        change ((M - 3 * b : ℝ) : EReal) ≤ (realTruncation U ψ (M - 3 * b) z : EReal)
        rw [h.realTruncation_eq _ (hs hz)]
        exact le_max_right _ _
      have hlo' : M - 3 * b ≤ t z := by exact_mod_cast hlo
      exact hlo'.trans hreg.1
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

/-- Smooth negative subharmonic dips, uniformly bounded and uniformly deep on the pole set. -/
theorem exists_bounded_dips (h : IsPSHOn ψ U) (hU : IsOpen U)
    (hM : ∀ z ∈ U, ψ z ≤ (M : EReal)) (hS : IsCompact S) (hs : S ⊆ U)
    (hK : IsCompact K) (hk : K ⊆ S) (hp : ∀ z ∈ K, ψ z = ⊥)
    {b : ℝ} (hb : 0 < b) :
    ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧
      (∀ z ∈ S, -3 ≤ u z ∧ u z ≤ 0 ∧
        (ψ z ≠ ⊥ → ((ψ z).toReal - M) / b ≤ u z) ∧
        ∀ v, 0 ≤ leviValue u z v) ∧ (∀ z ∈ K, u z ≤ -2) := by
  obtain ⟨f, hf, hfs, hfk⟩ := regular_pole_bounded h hU hM hS hs hK hk hp hb
  let u : E → ℝ := fun z => b⁻¹ * (f z + -M)
  refine ⟨u, ?_, ?_, ?_⟩
  · exact contDiff_const.mul (hf.add contDiff_const)
  · intro z hz
    obtain ⟨hl, hu, hfin, hlevi⟩ := hfs z hz
    have hb' : 0 < b⁻¹ := inv_pos.mpr hb
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [u]; rw [inv_mul_eq_div, le_div_iff₀ hb]; linarith
    · dsimp [u]; apply mul_nonpos_of_nonneg_of_nonpos hb'.le; linarith
    · intro hzfin
      dsimp [u]; rw [inv_mul_eq_div, div_le_div_iff_of_pos_right hb]; linarith [hfin hzfin]
    · intro v
      dsimp [u]
      rw [leviValue_const_mul _ ((hf.of_le (by simp)).contDiffAt.add contDiffAt_const),
        leviValue_add ((hf.of_le (by simp)).contDiffAt) contDiffAt_const, leviValue_const]
      simpa using mul_nonneg hb'.le (hlevi v)
  · intro z hz
    dsimp [u]; rw [inv_mul_eq_div, div_le_iff₀ hb]; linarith [hfk z hz]

/-- A sequence of smooth negative subharmonic dips tends to zero at every finite point. -/
theorem exists_bounded_dip_sequence (h : IsPSHOn ψ U) (hU : IsOpen U)
    (hM : ∀ z ∈ U, ψ z ≤ (M : EReal)) (hS : IsCompact S) (hs : S ⊆ U)
    (hK : IsCompact K) (hk : K ⊆ S) (hp : ∀ z ∈ K, ψ z = ⊥) :
    ∃ u : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (u n)) ∧
      (∀ n z, z ∈ S → -3 ≤ u n z ∧ u n z ≤ 0 ∧
        ∀ v, 0 ≤ leviValue (u n) z v) ∧
      (∀ n z, z ∈ K → u n z ≤ -2) ∧
      ∀ z ∈ S, ψ z ≠ ⊥ → Tendsto (fun n => u n z) atTop (𝓝 0) := by
  have hex (n : ℕ) := exists_bounded_dips h hU hM hS hs hK hk hp
    (b := (n : ℝ) + 1) (by positivity)
  choose u hu hs' hk' using hex
  refine ⟨u, hu, ?_, hk', ?_⟩
  · intro n z hz
    exact ⟨(hs' n z hz).1, (hs' n z hz).2.1, (hs' n z hz).2.2.2⟩
  · intro z hz hzfin
    have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
      exact Filter.tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
        tendsto_natCast_atTop_atTop
    have hlo : Tendsto (fun n : ℕ => ((ψ z).toReal - M) / ((n : ℝ) + 1))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hden
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun n => (hs' n z hz).2.2.1 hzfin) (fun n => (hs' n z hz).2.1)

/-- A compact subset of a polar set has bounded smooth subharmonic dips whose values tend to zero
almost everywhere on any prescribed compact set containing it. -/
theorem polar_bounded_dip_sequence {K S : Set ℂ} (hK : IsCompact K) (hS : IsCompact S)
    (hk : K ⊆ S) (hp : IsPluripolar K) :
    ∃ u : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ ∞ (u n)) ∧
      (∀ n z, z ∈ S → -3 ≤ u n z ∧ u n z ≤ 0 ∧
        ∀ v, 0 ≤ leviValue (u n) z v) ∧
      (∀ n z, z ∈ K → u n z ≤ -2) ∧
      ∀ᵐ z ∂complexVolume ℂ, z ∈ S → Tendsto (fun n => u n z) atTop (𝓝 0) := by
  obtain ⟨ψ, hψ, hfin, hpole⟩ := hp
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : ℂ)
  let r : ℝ := |R| + 2
  have hs : S ⊆ ball (0 : ℂ) r := by
    intro z hz
    have hz' : dist z 0 ≤ R := hR hz
    change dist z 0 < |R| + 2
    linarith [le_abs_self R]
  have hbig : ball (0 : ℂ) r ⊆ closedBall 0 (r + 1) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  obtain ⟨M, _, hM⟩ := hψ.compact_bound (isCompact_closedBall (0 : ℂ) (r + 1)) (subset_univ _)
  obtain ⟨u, hu, hub, huk, hulim⟩ := exists_bounded_dip_sequence
    (hψ.mono (subset_univ _)) isOpen_ball (fun z hz => hM z (hbig hz)) hS hs hK hk hpole
  refine ⟨u, hu, hub, huk, ?_⟩
  filter_upwards [hψ.ae_ne_bot_univ (complexVolume ℂ) hfin] with z hz hzS
  exact hulim z hzS hz

end OTConverse
