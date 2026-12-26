module

public import OTConverse.Plane.LocalPoles.AeFinite
public import OTConverse.Plane.Removal.Cutoff

/-!
# Small-energy cutoffs from a local pole

Almost-everywhere finiteness on the connected neighborhood supplies the
convergence used by the same energy and transition estimates as for a
global pole. No global pole function is assumed here.
-/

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
  exact ⟨u, hu, fun n z hz => ⟨(hub n z hz).1, (hub n z hz).2.1⟩, huk, hulim,
    dip_energy_tendsto_zero hu hub hulim hη hc hη0 hηS⟩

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
  obtain ⟨u, hu, hub, huk, hulim, huenergy⟩ :=
    local_pole_dips_energy hU hcU hψ hfin hM hK hS hk hs hp hη hc hη0 hηS
  exact small_energy_cutoffs_of_dips hu hub huk hulim hη hc hη0 hηS huenergy

end OTConverse
