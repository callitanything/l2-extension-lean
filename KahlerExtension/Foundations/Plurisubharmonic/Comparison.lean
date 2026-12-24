module

public import KahlerExtension.Foundations.Plurisubharmonic.DeficitLsc
public import KahlerExtension.Foundations.Plurisubharmonic.RotatedBall

/-!
# Pointwise comparison from almost everywhere comparison

Lemma 5.2(c). On an open set, compare a plurisubharmonic
function against an upper semicontinuous function. This applies
even if both functions are identically minus infinity.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E} {φ ψ : E → EReal}

/-- Let `φ` be plurisubharmonic and `ψ` upper semicontinuous on an open set `D`. If `φ ≤ ψ` almost
everywhere on `D`, then `φ ≤ ψ` at every point of `D`. -/
theorem IsPSHOn.le_of_ae_le (hφ : IsPSHOn φ D) (hD : IsOpen D)
    (hψ : UpperSemicontinuousOn ψ D) (hae : φ ≤ᵐ[μ.restrict D] ψ) :
    ∀ x ∈ D, φ x ≤ ψ x := by
  intro x hx
  by_contra hn
  have hlt : ψ x < φ x := lt_of_not_ge hn
  obtain ⟨c, hcψ, hcφ⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨M, hφM, _⟩ := EReal.exists_between_coe_real (hφ.2.1 x hx)
  have hψnear : {z | ψ z < (c : EReal)} ∈ 𝓝 x := by
    have hh := hψ x hx (c : EReal) hcψ
    rwa [nhdsWithin_eq_nhds.mpr (hD.mem_nhds hx)] at hh
  have hφnear : {z | φ z < (M : EReal)} ∈ 𝓝 x := by
    have hh := hφ.1 x hx (M : EReal) hφM
    rwa [nhdsWithin_eq_nhds.mpr (hD.mem_nhds hx)] at hh
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hD.mem_nhds hx) (inter_mem hψnear hφnear))
  let B := ball x r
  have hBD : B ⊆ D := fun z hz => (hrsub hz).1
  have hBφ : IsPSHOn φ B := hφ.mono hBD
  have hBM : ∀ z ∈ B, φ z ≤ M := fun z hz => le_of_lt (hrsub hz).2.2
  let V := localDeficit B M φ
  have hV : Measurable V := hBφ.measurable_localDeficit isOpen_ball M
  have hmean : ∀ w ∈ ball (0 : E) r, (∫⁻ a : Circle, V (x + (a : ℂ) • w) ∂circleLaw) ≤ V x := by
    intro w hw
    apply hBφ.localDeficit_mean hBM x w
    intro a ha
    change dist (x + a • w) x < r
    have hw' : ‖w‖ < r := by simpa [mem_ball_zero_iff] using hw
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ha) hw'
  have hu := lintegral_ball_le_of_circle (μ := μ) hV hmean
  have haeB : ∀ᵐ z ∂μ.restrict B, φ z ≤ ψ z :=
    ae_mono (Measure.restrict_mono hBD le_rfl) hae
  have hBae : ∀ᵐ z ∂μ.restrict B, ((M : EReal) - (c : EReal)).toENNReal ≤ V z := by
    filter_upwards [haeB, ae_restrict_mem isOpen_ball.measurableSet] with z hz hzB
    have hzφ : φ z ≤ (c : EReal) := hz.trans (le_of_lt (hrsub hzB).2.1)
    have hcomp := EReal.sub_le_sub (le_refl (M : EReal)) hzφ
    have hh := EReal.toENNReal_le_toENNReal hcomp
    simpa [V, localDeficit, deficit, hzB] using hh
  have hl : ((M : EReal) - (c : EReal)).toENNReal * μ B ≤ ∫⁻ z in B, V z ∂μ := by
    calc
      _ = ∫⁻ _ in B, ((M : EReal) - (c : EReal)).toENNReal ∂μ := (setLIntegral_const _ _).symm
      _ ≤ _ := lintegral_mono_ae hBae
  have hVx : V x = ((M : EReal) - φ x).toENNReal := by
    change B.indicator (deficit M φ) x = _
    rw [indicator_of_mem (show x ∈ B from mem_ball_self hr)]
    rfl
  have hstrict : V x < ((M : EReal) - (c : EReal)).toENNReal := by
    rw [hVx]
    exact deficit_lt_deficit hcφ (le_of_lt hφM)
  have hmeasure : μ B = μ (ball (0 : E) r) := by
    have hh := lintegral_ball_rotate μ x r (fun _ => (1 : ℝ≥0∞)) 1
    simpa only [setLIntegral_one] using hh.symm
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hpos : μ (ball (0 : E) r) ≠ 0 := (isOpen_ball.measure_pos μ ⟨0, mem_ball_self hr⟩).ne'
  have hfinite : μ (ball (0 : E) r) ≠ ∞ := ne_of_lt (lt_of_le_of_lt (measure_mono ball_subset_closedBall) (isCompact_closedBall (0 : E) r).measure_lt_top)
  rw [hmeasure] at hl
  have hcontr := ENNReal.mul_lt_mul_left hpos hfinite hstrict
  exact (not_lt_of_ge (hl.trans hu)) hcontr

/-- Two plurisubharmonic functions on an open set that agree almost everywhere there agree at
every point of the set. -/
theorem IsPSHOn.eqOn_of_ae_eq (hφ : IsPSHOn φ D) (hD : IsOpen D)
    (hψ : IsPSHOn ψ D) (hae : φ =ᵐ[μ.restrict D] ψ) : EqOn φ ψ D := by
  intro x hx
  apply le_antisymm
  · exact hφ.le_of_ae_le hD hψ.1 (hae.mono fun _ h => h.le) x hx
  · exact hψ.le_of_ae_le hD hφ.1 (hae.mono fun _ h => h.symm.le) x hx

end KahlerExtension
