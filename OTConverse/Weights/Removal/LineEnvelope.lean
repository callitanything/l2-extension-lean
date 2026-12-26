module

public import OTConverse.Weights.Removal.Envelope
public import OTConverse.Weights.Removal.Barrier
public import OTConverse.Weights.Removal.Attenuation
public import OTConverse.Weights.Removal.MinorantMean
public import OTConverse.Weights.Removal.ShiftDisc
public import KahlerExtension.Foundations.Plurisubharmonic.Comparison
public import KahlerExtension.Foundations.Plurisubharmonic.MeanBound

/-!
# Upper extensions across a pole set on a complex line

Add a positive multiple of a nonpositive pole function to produce a minorant.
Choose the coefficients after the approximating centers so that the added term
tends to zero there, even when the pole function has no uniform lower bound.
-/

public section
noncomputable section

open Set MeasureTheory Metric Filter Topology KahlerExtension
open scoped ENNReal

namespace OTConverse

/-- Adding a positive multiple of a nonpositive extended-real number cannot increase an
extended-real number. -/
theorem ereal_add_pos_mul_nonpos (a u : EReal) {ε : ℝ} (hε : 0 < ε) (hu : u ≤ 0) :
    a + (ε : EReal) * u ≤ a := by
  cases u with
  | bot => simp [EReal.coe_mul_bot_of_pos hε]
  | top => simp at hu
  | coe u =>
    have hu' : u ≤ 0 := by exact_mod_cast hu
    cases a with
    | bot => simp
    | top => simp
    | coe a =>
      rw [← EReal.coe_mul, ← EReal.coe_add]
      exact_mod_cast (show a + ε * u ≤ a by nlinarith)

/-- The upper-limit extension across a pole set is plurisubharmonic, provided the original function
is bounded above and the pole function is nonpositive. -/
theorem upperExtension_psh_of_pole {U W : Set ℂ} {φ u : ℂ → EReal}
    (hU : IsOpen U) (hW : IsOpen W) (hWU : W ⊆ U)
    (hφ : IsPSHOn φ W) (hu : IsPSHOn u U)
    {M₀ : ℝ} (hM₀ : ∀ z ∈ W, φ z ≤ (M₀ : EReal))
    (hu0 : ∀ z ∈ U, u z ≤ 0) (hpole : ∀ z ∈ U \ W, u z = ⊥)
    (hufin : ∀ᵐ z ∂complexVolume ℂ, z ∈ W → u z ≠ ⊥) :
    IsPSHOn (upperExtension W φ) U := by
  classical
  let C : Set ℂ := {z | z ∈ W ∧ u z ≠ ⊥}
  let ψ : ℂ → EReal := upperExtension W φ
  let ψC : ℂ → EReal := upperExtension C φ
  have hCsub : C ⊆ W := fun z hz => hz.1
  have hψusc : UpperSemicontinuous ψ := upperSemicontinuous_upperExtension W φ
  have hψCusc : UpperSemicontinuous ψC := upperSemicontinuous_upperExtension C φ
  have hφle : ∀ z ∈ W, φ z ≤ ψC z := by
    apply hφ.le_of_ae_le (μ := complexVolume ℂ) hW (hψCusc.upperSemicontinuousOn W)
    filter_upwards [ae_restrict_of_ae hufin, ae_restrict_mem hW.measurableSet] with z hz hzW
    exact le_upperExtension_of_mem ⟨hzW, hz hzW⟩
  have heq : ψ = ψC := by
    funext z
    apply le_antisymm
    · exact upperExtension_le_of_usc_majorant hψCusc hφle z
    · exact upperExtension_mono_set hCsub φ z
  have hψbound (z : ℂ) : ψ z ≤ (M₀ : EReal) := by
    apply upperExtension_le_of_eventually_le
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hM₀ y hy
  apply isPSHOn_of_large_bound (hψusc.upperSemicontinuousOn U)
    (fun z hz => (hψbound z).trans_lt (EReal.coe_lt_top M₀))
  intro x v hd
  filter_upwards [eventually_ge_atTop M₀] with M hM
  have hψM (z : ℂ) : ψ z ≤ (M : EReal) :=
    (hψbound z).trans (by exact_mod_cast hM)
  by_cases hxbot : ψ x = ⊥
  · simp [deficit, hxbot]
  · have hxC : ψC x ≠ ⊥ := by simpa [heq] using hxbot
    obtain ⟨xs, hxlim, hxsC, hφlim⟩ := upperExtension_exists_seq hxC
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hxsC
    let ys : ℕ → ℂ := fun n => xs (max n N)
    have hmax : Tendsto (fun n : ℕ => max n N) atTop atTop :=
      Filter.tendsto_atTop_mono (fun n => le_max_left n N) tendsto_id
    have hyslim : Tendsto ys atTop (𝓝 x) := hxlim.comp hmax
    have hysC (n : ℕ) : ys n ∈ C := hN _ (le_max_right _ _)
    have hφys : Tendsto (fun n => φ (ys n)) atTop (𝓝 (ψ x)) := by
      rw [heq]
      simpa only [ys, ψC, Function.comp_def] using hφlim.comp hmax
    have huf (n : ℕ) : u (ys n) ≠ ⊥ ∧ u (ys n) ≠ ⊤ :=
      ⟨(hysC n).2, ne_of_lt (hu.2.1 _ (hWU (hysC n).1))⟩
    obtain ⟨ε, hε, hεlim⟩ := exists_positive_attenuation (fun n => u (ys n)) huf
    let β : ℕ → ℂ → EReal := fun n => polarBarrier W φ (fun z => (ε n : EReal) * u z)
    have hβ (n : ℕ) : IsPSHOn (β n) U := by
      apply isPSHOn_polarBarrier hU hW hWU hφ (hu.pos_mul (hε n)) ⟨M₀, hM₀⟩
      intro z hz
      rw [hpole z hz, EReal.coe_mul_bot_of_pos (hε n)]
    have hβbelow (n : ℕ) (z : ℂ) (hz : z ∈ U) : β n z ≤ ψ z := by
      by_cases hzW : z ∈ W
      · have hφψ : φ z ≤ ψ z := le_upperExtension_of_mem hzW
        simpa [β, polarBarrier, hzW] using
          (ereal_add_pos_mul_nonpos (φ z) (u z) (hε n) (hu0 z hz)).trans hφψ
      · simp [β, polarBarrier, hzW]
    have hval : Tendsto (fun n => β n (ys n)) atTop (𝓝 (ψ x)) := by
      have ha := EReal.continuousAt_add (p := (ψ x, 0))
        (Or.inr (by simp)) (Or.inr (by simp))
      have hpairs : Tendsto (fun n => (φ (ys n), (ε n : EReal) * u (ys n))) atTop (𝓝 (ψ x, 0)) := by
        simpa only [nhds_prod_eq] using hφys.prodMk hεlim
      have hs := ha.tendsto.comp hpairs
      have heβ (n : ℕ) : β n (ys n) = φ (ys n) + (ε n : EReal) * u (ys n) := by
        simp [β, polarBarrier, (hysC n).1]
      simpa only [Function.comp_def, add_zero, ← heβ] using hs
    exact deficit_mean_of_minorant_sequence hU (hψusc.upperSemicontinuousOn U)
      (fun z hz => hψM z) hβ hβbelow hd hyslim
      (eventually_shift_disc_subset hU hd hyslim) hval

end OTConverse
