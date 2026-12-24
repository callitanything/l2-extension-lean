module

public import KahlerExtension.Foundations.Plurisubharmonic.Deficit

/-!
# Uniform local disc comparisons

Local plurisubharmonicity in Lemma 5.2 gives circular inequalities
for discs with small variations of the center and direction. Only a
fixed ambient closed unit disc is used for the upper bound.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {D : Set E} {ψ : E → EReal} {x v : E} {M : ℝ}

/-- Let every point of `D` have an open neighborhood on which `ψ` is plurisubharmonic, and let the
closed disc `x + a v`, `‖a‖ ≤ 1`, lie in `D` with `ψ ≤ M` on it. For each parameter `z` in the
open unit disc, the deficit of `ψ` restricted to this disc satisfies the supermean inequality on
all circles with center sufficiently close to `z` and sufficiently small radius vector. -/
theorem locally_supermean_on_disc
    (hl : ∀ y ∈ D, ∃ U, IsOpen U ∧ y ∈ U ∧ IsPSHOn ψ U)
    (hd : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • v ∈ D)
    (hM : ∀ a : ℂ, ‖a‖ ≤ 1 → ψ (x + a • v) ≤ M)
    (z : ℂ) (hz : ‖z‖ < 1) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (z, 0),
      (∫⁻ a : Circle, localDeficit D M ψ (x + (p.1 + (a : ℂ) * p.2) • v) ∂circleLaw) ≤
        localDeficit D M ψ (x + p.1 • v) := by
  obtain ⟨U, hU, hzU, hψ⟩ := hl (x + z • v) (hd z (le_of_lt hz))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzU)
  have hc : Continuous (fun p : ℂ × ℂ => x + p.1 • v) := continuous_const.add (continuous_fst.smul continuous_const)
  have hs : Continuous (fun p : ℂ × ℂ => p.2 • v) := continuous_snd.smul continuous_const
  have hcenter : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, 0), dist (x + p.1 • v) (x + z • v) < δ / 2 := by
    have hh : ContinuousAt (fun p : ℂ × ℂ => dist (x + p.1 • v) (x + z • v)) (z, 0) :=
      (hc.dist continuous_const).continuousAt
    apply hh.eventually_lt_const
    simpa using (show (0 : ℝ) < δ / 2 by positivity)
  have hshift : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, 0), ‖p.2 • v‖ < δ / 2 := by
    have hh : ContinuousAt (fun p : ℂ × ℂ => ‖p.2 • v‖) (z, 0) := hs.norm.continuousAt
    apply hh.eventually_lt_const
    simpa using (show (0 : ℝ) < δ / 2 by positivity)
  have hdisc : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, 0), ‖p.1‖ + ‖p.2‖ < 1 := by
    have hh : ContinuousAt (fun p : ℂ × ℂ => ‖p.1‖ + ‖p.2‖) (z, 0) :=
      (continuous_fst.norm.add continuous_snd.norm).continuousAt
    apply hh.eventually_lt_const
    simpa using hz
  filter_upwards [hcenter, hshift, hdisc] with p hp hs' hd'
  have hpatch (a : ℂ) (ha : ‖a‖ ≤ 1) : x + (p.1 + a * p.2) • v ∈ U := by
    apply hδsub
    change dist (x + (p.1 + a * p.2) • v) (x + z • v) < δ
    have he : x + (p.1 + a * p.2) • v = (x + p.1 • v) + a • (p.2 • v) := by simp [add_smul, mul_smul, add_assoc]
    rw [he]
    have hh := dist_triangle ((x + p.1 • v) + a • (p.2 • v)) (x + p.1 • v) (x + z • v)
    have hn : ‖a • (p.2 • v)‖ ≤ ‖p.2 • v‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) ha
    have hh' : dist ((x + p.1 • v) + a • (p.2 • v)) (x + p.1 • v) ≤ ‖p.2 • v‖ := by
      simpa [dist_eq_norm] using hn
    linarith
  have hglobal (a : ℂ) (ha : ‖a‖ ≤ 1) : ‖p.1 + a * p.2‖ ≤ 1 := by
    have hh := norm_add_le p.1 (a * p.2)
    have hn : ‖a * p.2‖ ≤ ‖p.2‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ha
    linarith
  have hcenterD : x + p.1 • v ∈ D := by
    simpa using hd p.1 (by have := hglobal 0 (by simp); simpa using this)
  have hmean := hψ.2.2 (x + p.1 • v) (p.2 • v)
    (fun a ha => by simpa [add_smul, mul_smul, add_assoc] using hpatch a ha) M
    (fun a ha => by simpa [add_smul, mul_smul, add_assoc] using hM (p.1 + a * p.2) (hglobal a ha))
  have heq : (fun a : Circle => localDeficit D M ψ (x + (p.1 + (a : ℂ) * p.2) • v)) =
      (fun a : Circle => deficit M ψ ((x + p.1 • v) + (a : ℂ) • (p.2 • v))) := by
    funext a
    have hmem : x + (p.1 + (a : ℂ) * p.2) • v ∈ D := hd _ (hglobal a (by simp))
    simp only [localDeficit, indicator_of_mem hmem]
    simp [add_smul, mul_smul, add_assoc]
  rw [heq]
  simpa [localDeficit, hcenterD] using hmean

end KahlerExtension
