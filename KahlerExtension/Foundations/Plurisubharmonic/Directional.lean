module

public import KahlerExtension.Foundations.Potentials.PrescribedLevi
public import KahlerExtension.Foundations.Plurisubharmonic.IntegrableDeficit
public import KahlerExtension.Foundations.Plurisubharmonic.RealMean
public import KahlerExtension.Foundations.Plurisubharmonic.TestFatou

/-!
# Mass in a fixed complex direction

In the first step of Lemma 7.1 the center may be a pole. A smooth
point in the smaller ball supplies the required integrability.
The Levi form is evaluated only on the open smooth locus.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {ψ : E → EReal} {x y : E} {R M : ℝ}
  {D : Set E} {f : E → ℝ} {q : E → E → ℝ}

/-- Let `ψ` be plurisubharmonic and at most `M` on `ball x (4 R)`, and let `D` be an open set that
meets `ball x R`. Suppose that on `D ∩ ball x (4 R)` the function `ψ` equals a real function `f`
of class `C²` with Levi form `q`. Then for each direction `v` the positive part of `q z v` has
finite integral over `ball x (R / 2) ∩ D`. The center `x` may be a pole of `ψ`. -/
theorem IsPSHOn.directional_mass (h : IsPSHOn ψ (ball x (4 * R)))
    (hM : ∀ z ∈ ball x (4 * R), ψ z ≤ M)
    (hD : IsOpen D) (hy : y ∈ D ∩ ball x R)
    (hf : ∀ z ∈ D ∩ ball x (4 * R), ψ z = f z ∧ ContDiffAt ℝ 2 f z ∧
      ∀ v, leviValue f z v = q z v) (v : E) :
    (∫⁻ z in ball x (R / 2) ∩ D, ENNReal.ofReal (q z v) ∂μ) < ∞ := by
  have hR : 0 < R := lt_of_le_of_lt dist_nonneg hy.2
  have hsub : ball x (2 * R) ⊆ ball x (4 * R) := by
    intro z hz
    simp only [mem_ball] at hz ⊢
    linarith
  have hyt : ψ y ≠ ⊥ := by
    have hy4 : y ∈ D ∩ ball x (4 * R) := ⟨hy.1, by have hd : dist y x < R := hy.2; change dist y x < 4 * R; linarith⟩
    rw [(hf y hy4).1]
    simp
  let U := ball x (2 * R)
  let u : E → ℝ := fun z => (localDeficit U M ψ z).toReal
  have hi : Integrable u μ := h.integrable_deficit hM hy.2 hyt
  have hm : Measurable u := ((h.mono hsub).measurable_localDeficit isOpen_ball M).ennreal_toReal
  have hfin := h.lintegral_deficit_lt_top (μ := μ) hM hy.2 hyt
  have hmean : ∀ w : E, ‖w‖ < R → ∀ᵐ z ∂μ, z ∈ ball x R → circleShift u w z ≤ u z := by
    intro w hw
    exact (h.mono hsub).ae_circleShift_le (fun z hz => hM z (hsub hz)) hfin hw
  apply lintegral_lt_top_of_circle_loss hi hm (fun _ => ENNReal.toReal_nonneg) hR hmean
    (isOpen_ball.inter hD).measurableSet inter_subset_left v
  intro z hz
  have hz4 : z ∈ D ∩ ball x (4 * R) := ⟨hz.2, by have hd : dist z x < R / 2 := hz.1; change dist z x < 4 * R; linarith⟩
  have hz2 : z ∈ U := by have hd : dist z x < R / 2 := hz.1; change dist z x < 2 * R; linarith
  have hneigh : ∀ᶠ y in 𝓝 z, u y = M - f y := by
    filter_upwards [(hD.inter isOpen_ball).mem_nhds ⟨hz.2, hz2⟩] with y hy
    have hy4 : y ∈ D ∩ ball x (4 * R) := ⟨hy.1, hsub hy.2⟩
    have heq := (hf y hy4).1
    have hle : f y ≤ M := EReal.coe_le_coe_iff.mp (heq ▸ hM y (hsub hy.2))
    exact localDeficit_real hy.2 heq hle
  simpa [(hf z hz4).2.2 v] using tendsto_circle_loss (hf z hz4).2.1 hneigh v

/-- Let `q` have a plurisubharmonic potential on the open set `U` in the sense of
`HasLeviPotential`, and let `x ∈ U` lie in the closure of the open set `D`. There is an open
neighborhood `B ⊆ U` of `x`, independent of the direction, such that for every `v` the positive
part of `q z v` has finite integral over `B ∩ D`. -/
theorem HasLeviPotential.finite_directional_mass {U : Set E}
    (h : HasLeviPotential D U q) (hU : IsOpen U) (hD : IsOpen D) (hx : x ∈ U ∩ closure D) :
    ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ U ∧
      ∀ v : E, (∫⁻ z in B ∩ D, ENNReal.ofReal (q z v) ∂μ) < ∞ := by
  obtain ⟨ψ, f, hψ, hf⟩ := h
  obtain ⟨M, hM, _⟩ := EReal.exists_between_coe_real (hψ.2.1 x hx.1)
  have hnear : {z | ψ z < (M : EReal)} ∈ 𝓝 x := by
    have hh := hψ.1 x hx.1 (M : EReal) hM
    rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx.1)] at hh
    exact hh
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx.1) hnear)
  let R : ℝ := δ / 8
  have hR : 0 < R := by dsimp [R]; positivity
  have h4 : ball x (4 * R) ⊆ U := by
    intro z hz
    apply (hδsub ?_).1
    have hd : dist z x < 4 * R := hz
    change dist z x < δ
    dsimp [R] at hd
    linarith
  have hbound : ∀ z ∈ ball x (4 * R), ψ z ≤ M := by
    intro z hz
    have hd : dist z x < 4 * R := hz
    have hzδ : z ∈ ball x δ := by
      change dist z x < δ
      dsimp [R] at hd
      linarith
    exact le_of_lt (hδsub hzδ).2
  obtain ⟨y, hyball, hyD⟩ := (_root_.mem_closure_iff.mp hx.2) (ball x R) isOpen_ball (mem_ball_self hR)
  have hpot : ∀ z ∈ D ∩ ball x (4 * R), ψ z = f z ∧ ContDiffAt ℝ 2 f z ∧
      ∀ v, leviValue f z v = q z v := by
    intro z hz
    exact hf z ⟨hz.1, h4 hz.2⟩
  refine ⟨ball x (R / 2), isOpen_ball, mem_ball_self (by positivity), ?_, ?_⟩
  · exact (ball_subset_ball (by linarith : R / 2 ≤ 4 * R)).trans h4
  · intro v
    exact (hψ.mono h4).directional_mass hbound hD ⟨hyD, hyball⟩ hpot v

end KahlerExtension
