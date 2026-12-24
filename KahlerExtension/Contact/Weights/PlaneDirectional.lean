module

public import KahlerExtension.Contact.Weights.GoodEnergy
public import KahlerExtension.Contact.Weights.SmoothDual
public import KahlerExtension.Contact.Weights.BadLimit
public import KahlerExtension.Contact.Weights.WindowSequence
public import KahlerExtension.Contact.Weights.DirectionalLimit

/-!
# Testing a directional derivative on the plane

In Lemma 6.3 the uniform estimate is only needed for compact
tests. Choose the good set using the local energy bound for
this test, then approximate the input on the union of the
required compact sets. The final bound is independent of the
test and of the scalar contraction.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D N F : Set E} {g : E → ℝ} {a b : E} {c s K : ℝ} {U : Set E}
  {u : E → ℝ} {M : ℝ} {ξ : E → ℝ} {φ : ℝ → ℝ} {H : ℝ}

/-- The uniform directional estimate of Lemma 6.3 on one space with the mass tests. Let u ≥ 0 be
plurisubharmonic on the open set `U ⊇ D`, with a weight window (ξ, M, H) for the compact set `F`,
and let a be a unit vector with a unit vector b orthogonal to it. For every C¹ function g with
compact support in `N ∩ D` and every C¹ function φ with |φ'| ≤ 1, the integral of φ(u) times the
derivative of g in the direction a has absolute value at most (s K / c) · 4 M² H vol(supp ξ) + 2
plus the integral of g². -/
theorem HasPlaneMassTests.directional_bound (ht : HasPlaneMassTests D N F c s K) (hF : IsCompact F)
    (hc : 0 < c) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hξ : IsWeightWindow U u F ξ M H)
    (hU : IsOpen U) (hu : IsPSHOn (fun z => (u z : EReal)) U)
    (h0 : ∀ z ∈ U, 0 ≤ u z) (hD : D ⊆ U)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (hgd : tsupport g ⊆ N ∩ D)
    (hφ : ContDiff ℝ 1 φ) (hdφ : ∀ x, |deriv φ x| ≤ 1) :
    |∫ z, φ (u z) * fderiv ℝ g z a ∂complexVolume E| ≤ (s * K / c) * (4 * (M ^ 2 * H * (complexVolume E).real (tsupport ξ))) + 2 + ∫ z, g z ^ 2 ∂complexVolume E := by
  obtain ⟨θ, w, hθ, hθc, hθ0, hθone, hθu, hw, hlimit⟩ := ht
  let S : Set E := tsupport g
  have hS : IsCompact S := hgc
  have hSD : S ⊆ N ∩ D := hgd
  have hSU : S ⊆ U := hSD.trans (inter_subset_right.trans hD)
  obtain ⟨γ, R, K', hγ⟩ := exists_weight_window hU hu hS hSU
  let B : ℝ := 2 * (R ^ 2 * K' * (complexVolume E).real (tsupport γ))
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (sq_nonneg R) hγ.2.2.2.2.2.2.2.1)
      measureReal_nonneg)
  have hδ : 0 < (B + 1)⁻¹ := inv_pos.mpr (by linarith)
  obtain ⟨j, hj⟩ := exists_good_index (μ := complexVolume E) (S := S)
    (fun j => (hw j).1) hg.continuous hS hSD hlimit hδ
  let Y : Set E := tsupport θ ∩ tsupport (w j)
  have hY : IsCompact Y := hθc.inter_right (isClosed_tsupport _)
  have hYU : Y ⊆ U := (hw j).2.1.trans hD
  obtain ⟨f, B', hf, hbound, hconv⟩ := weight_window_sequence hU hu h0 hξ hγ hY hYU
  have hfixed : ∀ᶠ n in atTop,
      |∫ z, φ (f n z) * fderiv ℝ g z a ∂complexVolume E| ≤
        (s * K / c) * (4 * (M ^ 2 * H * (complexVolume E).real (tsupport ξ))) + 2 +
          ∫ z, g z ^ 2 ∂complexVolume E := by
    filter_upwards [hbound] with n hn
    have hnon (z : E) (hz : z ∈ S ∪ Y ∪ F ∪ tsupport ξ) :
        0 ≤ f n z ∧ ∀ v, 0 ≤ leviValue (f n) z v := by
      have hz' : z ∈ tsupport ξ ∪ tsupport γ ∪ Y := by
        rcases hz with ((hzS | hzY) | hzF) | hzξ
        · exact Or.inl (Or.inr (hγ.subset hzS))
        · exact Or.inr hzY
        · exact Or.inl (Or.inl (hξ.subset hzF))
        · exact Or.inl (Or.inl hzξ)
      exact ⟨((hf n).2 z hz').1.1, ((hf n).2 z hz').2⟩
    have hgood := plane_energy_on_good (μ := complexVolume E) ha hb hab hS hF hc hs hK
      hθ hθc hθ0 (fun z hz => hθone z (hSD hz).1) hθu (hw j).1 (hw j).2.2.1
      (hw j).2.2.2 hξ.1 hξ.2.1 hξ.2.2.2.1 hξ.2.2.2.2.1
      hξ.2.2.2.2.2.2.2.1 hξ.2.2.2.2.2.2.2.2 (hf n).1 hnon hn.1
    have hlocal := hγ.local_energy (μ := complexVolume E) hS (hf n).1
      (fun z hz => ⟨((hf n).2 z (Or.inl (Or.inr hz))).1.1, hn.2 z hz⟩)
      a ha (fun z hz => ((hf n).2 z (Or.inl (Or.inr hz))).2 a)
    have hbad : (∫ z in S \ leviSuperlevel (w j) c, g z ^ 2 ∂complexVolume E) ≤ (B + 1)⁻¹ := hj
    exact smooth_dual_of_good (W := leviSuperlevel (w j) c)
      ((isClosed_leviSuperlevel (hw j).1 c).measurableSet) (hf n).1 hg hgc hφ hdφ hgood
      (show (∫ z in S, (fderiv ℝ (f n) z a) ^ 2 ∂complexVolume E) ≤ B from hlocal) hbad
  have hpair := tendsto_directional_pairing (μ := complexVolume E) (fun n => (hf n).1.continuous)
    hg hgc hφ.continuous a
    (fun n z hz => ((hf n).2 z (Or.inl (Or.inr (hγ.subset hz)))).1) hconv
  exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hpair) hfixed

end KahlerExtension
