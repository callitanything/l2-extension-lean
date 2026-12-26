module

public import OTConverse.Plane.Removal.Dips
public import OTConverse.Plane.Removal.Transition

/-!
# Small-energy cutoffs near compact polar sets

The smooth transition in `small_energy_cutoffs_of_dips` uses only bounds, convergence and
energy. The local and global pole constructions both supply these inputs.
-/

public section
noncomputable section

open Complex Set MeasureTheory Filter Topology
open scoped ContDiff
open KahlerExtension

namespace OTConverse

/-- Apply a fixed smooth transition to a sequence with vanishing energy.
The gap between the values on the exceptional set and the limiting value
ensures that each cutoff vanishes on a neighborhood of the set. -/
theorem small_energy_cutoffs_of_dips {K S : Set ℂ} {u : ℕ → ℂ → ℝ}
    (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (hub : ∀ n z, z ∈ S → -3 ≤ u n z ∧ u n z ≤ 0)
    (huk : ∀ n z, z ∈ K → u n z ≤ -2)
    (hulim : ∀ᵐ z ∂complexVolume ℂ, z ∈ S → Tendsto (fun n => u n z) atTop (𝓝 0))
    {η : ℂ → ℝ} (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η)
    (hη0 : ∀ z, 0 ≤ η z) (hηS : tsupport η ⊆ S)
    (huenergy : Tendsto (fun n => ∫ z, η z * ((fderiv ℝ (u n) z (1 : ℂ)) ^ 2 +
      (fderiv ℝ (u n) z (Complex.I • (1 : ℂ))) ^ 2) ∂complexVolume ℂ) atTop (𝓝 0)) :
    ∃ χ : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ ∞ (χ n)) ∧
      (∀ n z, χ n z ∈ Icc (0 : ℝ) 1) ∧
      (∀ n z, z ∈ K → z ∉ tsupport (χ n)) ∧
      (∀ᵐ z ∂complexVolume ℂ, z ∈ S → Tendsto (fun n => χ n z) atTop (𝓝 1)) ∧
      Tendsto (fun n => ∫ z, η z * ((fderiv ℝ (χ n) z (1 : ℂ)) ^ 2 +
        (fderiv ℝ (χ n) z (Complex.I • (1 : ℂ))) ^ 2) ∂complexVolume ℂ) atTop (𝓝 0) := by
  let χ : ℕ → ℂ → ℝ := fun n z => Real.smoothTransition (u n z + 3 / 2)
  refine ⟨χ, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact Real.smoothTransition.contDiff.comp ((hu n).add contDiff_const)
  · intro n z
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro n z hz
    apply notMem_tsupport_iff_eventuallyEq.mpr
    have he : ∀ᶠ y in 𝓝 z, u n y < -(3 / 2 : ℝ) :=
      ((hu n).continuous.continuousAt.eventually_lt continuousAt_const (by linarith [huk n z hz]))
    filter_upwards [he] with y hy
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · filter_upwards [hulim] with z hz hzS
    have hx : Tendsto (fun n => u n z + 3 / 2) atTop (𝓝 (3 / 2 : ℝ)) := by
      simpa using (hz hzS).add_const (3 / 2 : ℝ)
    have ht := Real.smoothTransition.continuous.continuousAt.tendsto.comp hx
    have hone := Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    simpa [χ, Function.comp_def, hone] using ht
  · exact transition_energy_tendsto_zero (fun n => (hu n).of_le (by simp)) hη hc hη0
      (fun n z hz => ⟨(hub n z (hηS hz)).1, (hub n z (hηS hz)).2⟩) huenergy

/-- A compact polar set has smooth cutoffs that vanish near it, tend to one almost everywhere on a
prescribed compact set, and have vanishing local Dirichlet energy. -/
theorem polar_small_energy_cutoffs {K S : Set ℂ} (hK : IsCompact K) (hS : IsCompact S)
    (hk : K ⊆ S) (hp : IsPluripolar K) {η : ℂ → ℝ} (hη : ContDiff ℝ 2 η)
    (hc : HasCompactSupport η) (hη0 : ∀ z, 0 ≤ η z) (hηS : tsupport η ⊆ S) :
    ∃ χ : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ ∞ (χ n)) ∧
      (∀ n z, χ n z ∈ Icc (0 : ℝ) 1) ∧
      (∀ n z, z ∈ K → z ∉ tsupport (χ n)) ∧
      (∀ᵐ z ∂complexVolume ℂ, z ∈ S → Tendsto (fun n => χ n z) atTop (𝓝 1)) ∧
      Tendsto (fun n => ∫ z, η z * ((fderiv ℝ (χ n) z (1 : ℂ)) ^ 2 +
        (fderiv ℝ (χ n) z (Complex.I • (1 : ℂ))) ^ 2) ∂complexVolume ℂ) atTop (𝓝 0) := by
  obtain ⟨u, hu, hub, huk, hulim, huenergy⟩ := polar_dips_energy hK hS hk hp hη hc hη0 hηS
  exact small_energy_cutoffs_of_dips hu hub huk hulim hη hc hη0 hηS huenergy

end OTConverse
