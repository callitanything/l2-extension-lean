module

public import OTConverse.Plane.Removal.Regular
public import OTConverse.Plane.Removal.Energy

/-!
# Smooth dips with vanishing local energy

Here a dip is a smooth subharmonic function between −3 and 0 on the test set, with values at
most −2 on the exceptional compact set. Translate it by 3 to apply the nonnegative energy
estimate.
-/

public section
noncomputable section

open Complex Set MeasureTheory Filter Topology
open scoped ContDiff
open KahlerExtension

namespace OTConverse

/-- A uniformly bounded sequence of smooth subharmonic functions converging
almost everywhere to their upper bound has vanishing local Dirichlet energy.
Here the bounds are normalized to −3 and 0. -/
theorem dip_energy_tendsto_zero {S : Set ℂ} {u : ℕ → ℂ → ℝ}
    (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (hub : ∀ n z, z ∈ S → -3 ≤ u n z ∧ u n z ≤ 0 ∧ ∀ v, 0 ≤ leviValue (u n) z v)
    (hulim : ∀ᵐ z ∂complexVolume ℂ, z ∈ S → Tendsto (fun n => u n z) atTop (𝓝 0))
    {η : ℂ → ℝ} (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η)
    (hη0 : ∀ z, 0 ≤ η z) (hηS : tsupport η ⊆ S) :
    Tendsto (fun n => ∫ z, η z * ((fderiv ℝ (u n) z (1 : ℂ)) ^ 2 +
      (fderiv ℝ (u n) z (Complex.I • (1 : ℂ))) ^ 2) ∂complexVolume ℂ) atTop (𝓝 0) := by
  let w : ℕ → ℂ → ℝ := fun n z => u n z + 3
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

/-- A compact polar set admits bounded smooth dips with vanishing Dirichlet energy on compact sets. -/
theorem polar_dips_energy {K S : Set ℂ} (hK : IsCompact K) (hS : IsCompact S)
    (hk : K ⊆ S) (hp : IsPluripolar K) {η : ℂ → ℝ} (hη : ContDiff ℝ 2 η)
    (hc : HasCompactSupport η) (hη0 : ∀ z, 0 ≤ η z) (hηS : tsupport η ⊆ S) :
    ∃ u : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ ∞ (u n)) ∧
      (∀ n z, z ∈ S → -3 ≤ u n z ∧ u n z ≤ 0) ∧
      (∀ n z, z ∈ K → u n z ≤ -2) ∧
      (∀ᵐ z ∂complexVolume ℂ, z ∈ S → Tendsto (fun n => u n z) atTop (𝓝 0)) ∧
      Tendsto (fun n => ∫ z, η z * ((fderiv ℝ (u n) z (1 : ℂ)) ^ 2 +
        (fderiv ℝ (u n) z (Complex.I • (1 : ℂ))) ^ 2) ∂complexVolume ℂ) atTop (𝓝 0) := by
  obtain ⟨u, hu, hub, huk, hulim⟩ := polar_bounded_dip_sequence hK hS hk hp
  exact ⟨u, hu, fun n z hz => ⟨(hub n z hz).1, (hub n z hz).2.1⟩, huk, hulim,
    dip_energy_tendsto_zero hu hub hulim hη hc hη0 hηS⟩

end OTConverse
