module

public import OTConverse.Basic.Properties
public import KahlerExtension.Foundations.Plurisubharmonic.Local
public import KahlerExtension.Foundations.Plurisubharmonic.Comparison
public import OTConverse.Weights.Removal.LineMean
public import OTConverse.Weights.Removal.CenterMean
public import KahlerExtension.Foundations.Plurisubharmonic.Congr
public import KahlerExtension.Foundations.Plurisubharmonic.ScalePSH
import Mathlib.Data.EReal.Inv

/-!
# Plurisubharmonic removal

The extension implication of Lemma 3.7 in the converse theorem.
The original open set can be any open subset of the ambient open set
satisfying the line condition and the stated local upper bounds.
-/

public section

noncomputable section

open Metric Set MeasureTheory Filter Topology KahlerExtension
open scoped ENNReal

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {D G : Set E} {φ : E → EReal}

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- A plurisubharmonic function that is locally bounded above at the
omitted points extends across a set of polar line defects. -/
theorem LineDefects.extend_psh (h : LineDefects D G) (hD : IsOpen D) (hG : IsOpen G)
    (hs : D ⊆ G) (hp : IsPSHOn φ D)
    (hb : ∀ x ∈ G \ D, ∃ U ∈ 𝓝 x, BoundedAboveOn φ (U ∩ D)) :
    ∃ ψ : E → EReal, IsPSHOn ψ G ∧ EqOn ψ φ D := by
  let ψ := upperExtension D φ
  have hψusc : UpperSemicontinuous ψ := upperSemicontinuous_upperExtension D φ
  have hψeq : EqOn ψ φ D := upperExtension_eq_on hp.1
  have hψtop : ∀ z ∈ G, ψ z < ⊤ := upperExtension_lt_top hp hb
  -- Use a representative supported in the target, as in holomorphic removal.
  refine ⟨G.indicator ψ, ?_, fun z hz => (indicator_of_mem (hs hz) ψ).trans (hψeq hz)⟩
  suffices hpsh : IsPSHOn ψ G from
    hpsh.congr (fun _ hz => (indicator_of_mem hz ψ).symm)
  apply IsPSHOn.of_local hG
  intro x hxG
  obtain ⟨M₀, hM₀, _⟩ := EReal.exists_between_coe_real (hψtop x hxG)
  have hnear : {z | ψ z < (M₀ : EReal)} ∈ 𝓝 x :=
    hψusc.upperSemicontinuousAt x _ hM₀
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hG.mem_nhds hxG) hnear)
  let B := ball x R
  have hBG : B ⊆ G := fun z hz => (hRsub hz).1
  have hBbound : ∀ z ∈ B, ψ z ≤ (M₀ : EReal) := fun z hz => le_of_lt (hRsub hz).2
  refine ⟨B, isOpen_ball, mem_ball_self hR, ?_⟩
  apply isPSHOn_of_large_bound (hψusc.upperSemicontinuousOn B)
    (fun z hz => hψtop z (hBG hz))
  intro y v hd
  filter_upwards [eventually_ge_atTop M₀] with M hMM
  have hBM (z : E) (hz : z ∈ B) : ψ z ≤ (M : EReal) :=
    (hBbound z hz).trans (by exact_mod_cast hMM)
  by_cases hybot : ψ y = ⊥
  · simp [deficit, hybot]
  · obtain ⟨xs, hxlim, hxD, hφlim⟩ := upperExtension_exists_seq hybot
    have hval : Tendsto (fun n => ψ (xs n)) atTop (𝓝 (ψ y)) := by
      apply hφlim.congr'
      filter_upwards [hxD] with n hn
      exact (hψeq hn).symm
    have hshift := eventually_shift_disc_subset isOpen_ball hd hxlim
    have hyB : y ∈ B := by simpa using hd 0 (by simp)
    have hxsB : ∀ᶠ n in atTop, xs n ∈ B := hxlim.eventually (isOpen_ball.mem_nhds hyB)
    have hmeans : ∀ᶠ n in atTop,
        (∫⁻ a : Circle, deficit M ψ (xs n + (a : ℂ) • v) ∂circleLaw) ≤ deficit M ψ (xs n) := by
      filter_upwards [hxD, hxsB, hshift] with n hnD hnB hnshift
      exact directional_mean_at_original h hD hp hBG hnD hnB hBM hnshift
    exact deficit_mean_of_center_limit isOpen_ball (hψusc.upperSemicontinuousOn B)
      hd hxlim hshift hval hmeans

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- A plurisubharmonic majorant on `G` supplies the local upper bounds for
removal. The extension agrees with `φ` on `D` even if the majorant does not. -/
theorem LineDefects.extend_psh_of_le (h : LineDefects D G) (hD : IsOpen D) (hG : IsOpen G)
    (hs : D ⊆ G) (hp : IsPSHOn φ D) {ψ : E → EReal} (hψ : IsPSHOn ψ G)
    (hle : ∀ y ∈ D, φ y ≤ ψ y) :
    ∃ v : E → EReal, IsPSHOn v G ∧ EqOn v φ D := by
  apply h.extend_psh hD hG hs hp
  intro x hx
  obtain ⟨M, hM, _⟩ := EReal.exists_between_coe_real (hψ.2.1 x hx.1)
  obtain ⟨U, hU, hu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hψ.1 x hx.1 _ hM)
  exact ⟨U, hU, M, fun y hy => (hle y hy.2).trans (le_of_lt (hu ⟨hy.1, hs hy.2⟩))⟩

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- A majorant of a positive multiple is enough for removal, even when
the weight has poles. Apply removal to the scaled weight and scale back. -/
theorem LineDefects.extend_psh_of_pos_mul_le (h : LineDefects D G) (hD : IsOpen D)
    (hG : IsOpen G) (hs : D ⊆ G) (hp : IsPSHOn φ D) {t : ℝ} (ht : 0 < t)
    {ψ : E → EReal} (hψ : IsPSHOn ψ G) (hle : ∀ y ∈ D, (t : EReal) * φ y ≤ ψ y) :
    ∃ v : E → EReal, IsPSHOn v G ∧ EqOn v φ D := by
  obtain ⟨v, hv, heq⟩ := h.extend_psh_of_le hD hG hs (hp.pos_mul ht) hψ hle
  refine ⟨_, hv.pos_mul (inv_pos.mpr ht), fun y hy => ?_⟩
  simp only [heq hy, ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ht.ne', EReal.coe_one, one_mul]

end OTConverse
