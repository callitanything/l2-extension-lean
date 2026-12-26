module

public import OTConverse.Plane.Removal.Regular
public import OTConverse.Plane.LocalPoles.AeFinite
public import OTConverse.Plane.Removal.Transition
public import OTConverse.Plane.Removal.Energy

/-! # Smooth dips with vanishing local energy -/

public section
noncomputable section

open Complex Set MeasureTheory Filter Topology
open scoped ContDiff
open KahlerExtension

namespace OTConverse

/-- A compact local pole set admits bounded smooth dips with vanishing Dirichlet energy. -/
theorem local_pole_dips_energy {U K S : Set ℂ} {ψ : ℂ → EReal} {M : ℝ}
    (hU : IsOpen U) (hcU : IsConnected U) (hψ : IsPSHOn ψ U)
    (hfin : ∃ y ∈ U, ψ y ≠ ⊥) (hM : ∀ z ∈ U, ψ z ≤ (M : EReal))
    (hK : IsCompact K) (hS : IsCompact S) (hk : K ⊆ S) (hs : S ⊆ U)
    (hp : ∀ z ∈ K, ψ z = ⊥) {η : ℂ → ℝ} (hη : ContDiff ℝ 2 η)
    (hc : HasCompactSupport η) (hη0 : ∀ z, 0 ≤ η z) (hηS : tsupport η ⊆ S) :
    ∃ u : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ ∞ (u n)) ∧
      (∀ n z, z ∈ S → -3 ≤ u n z ∧ u n z ≤ 0) ∧
      (∀ n z, z ∈ K → u n z ≤ -2) ∧
      (∀ᵐ z ∂complexVolume ℂ, z ∈ S → Tendsto (fun n => u n z) atTop (𝓝 0)) ∧
      Tendsto (fun n => ∫ z, η z * ((fderiv ℝ (u n) z (1 : ℂ)) ^ 2 +
        (fderiv ℝ (u n) z (Complex.I • (1 : ℂ))) ^ 2) ∂complexVolume ℂ) atTop (𝓝 0) := by
  obtain ⟨u, hu, hub, huk, hulim0⟩ := exists_bounded_dip_sequence hψ hU hM hS hs hK hk hp
  have hulim : ∀ᵐ z ∂complexVolume ℂ, z ∈ S → Tendsto (fun n => u n z) atTop (𝓝 0) := by
    filter_upwards [psh_ae_ne_bot_on hU hcU hψ hfin] with z hz hzS
    exact hulim0 z hzS (hz (hs hzS))
  refine ⟨u, hu, ?_, huk, hulim, ?_⟩
  · intro n z hz
    exact ⟨(hub n z hz).1, (hub n z hz).2.1⟩
  · let w : ℕ → ℂ → ℝ := fun n z => u n z + 3
    have hw (n : ℕ) : ContDiff ℝ 2 (w n) := ((hu n).of_le (by simp)).add contDiff_const
    have hb (n : ℕ) (z : ℂ) (hz : z ∈ tsupport η) : w n z ∈ Icc (0 : ℝ) 3 := by
      have hh := hub n z (hηS hz)
      change 0 ≤ u n z + 3 ∧ u n z + 3 ≤ 3
      constructor <;> linarith [hh.1, hh.2.1]
    have hl (n : ℕ) (z : ℂ) (hz : z ∈ tsupport η) :
        0 ≤ leviValue (w n) z (1 : ℂ) := by
      dsimp [w]
      rw [leviValue_add ((hu n).of_le (by simp)).contDiffAt contDiffAt_const, leviValue_const, add_zero]
      exact (hub n z (hηS hz)).2.2 _
    have hwlim : ∀ᵐ z ∂complexVolume ℂ, z ∈ tsupport η →
        Tendsto (fun n => w n z) atTop (𝓝 3) := by
      filter_upwards [hulim] with z hz hzη
      simpa [w] using (hz (hηS hzη)).add_const 3
    have he := energy_tendsto_zero hw hη hc hη0 hb hl hwlim
    have hder (n : ℕ) (z : ℂ) : fderiv ℝ (w n) z = fderiv ℝ (u n) z := by
      dsimp [w]
      rw [fderiv_fun_add ((hu n).differentiable (by simp) z) (differentiableAt_const (3 : ℝ))]
      simp
    simpa only [hder] using he

/-- A compact local pole set has smooth cutoffs that vanish near it, tend to one almost everywhere on a
prescribed compact set, and have vanishing local Dirichlet energy. -/
theorem local_pole_small_energy_cutoffs {U K S : Set ℂ} {ψ : ℂ → EReal} {M : ℝ}
    (hU : IsOpen U) (hcU : IsConnected U) (hψ : IsPSHOn ψ U)
    (hfin : ∃ y ∈ U, ψ y ≠ ⊥) (hM : ∀ z ∈ U, ψ z ≤ (M : EReal))
    (hK : IsCompact K) (hS : IsCompact S) (hk : K ⊆ S) (hs : S ⊆ U)
    (hp : ∀ z ∈ K, ψ z = ⊥) {η : ℂ → ℝ} (hη : ContDiff ℝ 2 η)
    (hc : HasCompactSupport η) (hη0 : ∀ z, 0 ≤ η z) (hηS : tsupport η ⊆ S) :
    ∃ χ : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ ∞ (χ n)) ∧
      (∀ n z, χ n z ∈ Icc (0 : ℝ) 1) ∧
      (∀ n z, z ∈ K → z ∉ tsupport (χ n)) ∧
      (∀ᵐ z ∂complexVolume ℂ, z ∈ S → Tendsto (fun n => χ n z) atTop (𝓝 1)) ∧
      Tendsto (fun n => ∫ z, η z * ((fderiv ℝ (χ n) z (1 : ℂ)) ^ 2 +
        (fderiv ℝ (χ n) z (Complex.I • (1 : ℂ))) ^ 2) ∂complexVolume ℂ) atTop (𝓝 0) := by
  obtain ⟨u, hu, hub, huk, hulim, huenergy⟩ := local_pole_dips_energy hU hcU hψ hfin hM hK hS hk hs hp hη hc hη0 hηS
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
    simpa [χ, Function.comp_def, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 / 2 by norm_num)] using ht
  · exact transition_energy_tendsto_zero (fun n => (hu n).of_le (by simp)) hη hc hη0
      (fun n z hz => ⟨(hub n z (hηS hz)).1, (hub n z (hηS hz)).2⟩) huenergy


end OTConverse
