module

public import KahlerExtension.Foundations.Current.RealIdentities

/-!
# Integrable coefficients from an open set of directions

Lemma 6.2, after integrating the plane estimates. An open set of
directions suffices. Perturbing one admissible vector determines every
diagonal value and then every coefficient.
-/

public section

noncomputable section

open Set MeasureTheory Topology Filter

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  {μ : Measure E} {D U : Set E} {A : E → E →L[ℂ] E}

/-- If `formValue (A z) a` is integrable on `D` for all `a` in a nonempty open set of directions,
then it is integrable on `D` for every direction. -/
theorem integrable_formValue_of_open (ho : IsOpen U) (hne : U.Nonempty)
    (hi : ∀ a ∈ U, IntegrableOn (fun z => formValue (A z) a) D μ) (b : E) :
    IntegrableOn (fun z => formValue (A z) b) D μ := by
  obtain ⟨a, ha⟩ := hne
  have hplus : Continuous (fun s : ℝ => a + s • b) := continuous_const.add (continuous_id.smul continuous_const)
  have hminus : Continuous (fun s : ℝ => a - s • b) := continuous_const.sub (continuous_id.smul continuous_const)
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, a + s • b ∈ U := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have hna : U ∈ 𝓝 (a + (0 : ℝ) • b) := by simpa using ho.mem_nhds ha
    have hh := (hplus.continuousAt (x := 0)).preimage_mem_nhds hna
    exact hh
  have hm : ∀ᶠ s : ℝ in 𝓝[>] 0, a - s • b ∈ U := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have hna : U ∈ 𝓝 (a - (0 : ℝ) • b) := by simpa using ho.mem_nhds ha
    have hh := (hminus.continuousAt (x := 0)).preimage_mem_nhds hna
    exact hh
  obtain ⟨s, hspos, hsp, hsm⟩ : ∃ s : ℝ, 0 < s ∧ a + s • b ∈ U ∧ a - s • b ∈ U := by
    have hh := hp.and (hm.and self_mem_nhdsWithin)
    obtain ⟨s, hsp, hsm, hs⟩ := hh.exists
    exact ⟨s, hs, hsp, hsm⟩
  have hint := ((hi _ hsp).add (hi _ hsm)).sub ((hi _ ha).const_mul 2)
  have he : (fun z => formValue (A z) (a + s • b) + formValue (A z) (a - s • b) - 2 * formValue (A z) a) =
      (fun z => (2 * s ^ 2) * formValue (A z) b) := by
    funext z
    rw [formValue_parallelogram]
    ring
  change IntegrableOn (fun z => formValue (A z) (a + s • b) + formValue (A z) (a - s • b) - 2 * formValue (A z) a) D μ at hint
  rw [he] at hint
  have hh := hint.const_mul (2 * s ^ 2)⁻¹
  have hs0 : s ≠ 0 := ne_of_gt hspos
  change Integrable (fun z => formValue (A z) b) (μ.restrict D)
  simpa [← mul_assoc, hs0] using hh

/-- If `formValue (A z) a` is integrable on `D` for all `a` in a nonempty open set of directions,
then every coefficient `realTwoForm (A z) v w` is integrable on `D`. -/
theorem integrable_realTwoForm_of_open (ho : IsOpen U) (hne : U.Nonempty)
    (hi : ∀ a ∈ U, IntegrableOn (fun z => formValue (A z) a) D μ) (v w : E) :
    IntegrableOn (fun z => realTwoForm (A z) v w) D μ := by
  have h1 := integrable_formValue_of_open ho hne hi (v - Complex.I • w)
  have h2 := integrable_formValue_of_open ho hne hi (v + Complex.I • w)
  have hh := (h1.sub h2).div_const 2
  have he : (fun z => (formValue (A z) (v - Complex.I • w) - formValue (A z) (v + Complex.I • w)) / 2) =
      (fun z => realTwoForm (A z) v w) := by
    funext z
    exact (realTwoForm_polarization (A z) v w).symm
  change IntegrableOn (fun z => (formValue (A z) (v - Complex.I • w) - formValue (A z) (v + Complex.I • w)) / 2) D μ at hh
  rw [he] at hh
  exact hh

end KahlerExtension
