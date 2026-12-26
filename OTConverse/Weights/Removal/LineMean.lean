module

public import OTConverse.Weights.Removal.LineEnvelope
public import KahlerExtension.Foundations.Pluripolar.NullPole

/-!
# Circular means along complex lines

Restrict to the affine line through the center and apply removal on the preimage of the
ambient ball. The center belongs to the original domain, so this part of the section is
governed by the line defect hypothesis.
-/

public section
noncomputable section

open Set MeasureTheory Metric Filter Topology KahlerExtension
open scoped ENNReal

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D G : Set E} {φ : E → EReal}

/-- At an original point, the upper extension satisfies the circular inequality on any complex
line disc contained in a bounded open ball with a uniform upper bound. -/
theorem line_mean_at_original (h : LineDefects D G) (hD : IsOpen D)
    (hp : IsPSHOn φ D) {q x : E} {R M : ℝ}
    (hB : ball q R ⊆ G) (hxD : x ∈ D) (hxB : x ∈ ball q R)
    (hM : ∀ z ∈ ball q R, upperExtension D φ z ≤ (M : EReal))
    (L : ℂ →ₗᵢ[ℂ] E) (w : ℂ)
    (hd : ∀ a : ℂ, ‖a‖ ≤ 1 → x + (a • w) • (L 1) ∈ ball q R) :
    (∫⁻ a : Circle, deficit M (upperExtension D φ) (x + ((a : ℂ) • w) • (L 1)) ∂circleLaw) ≤
      deficit M (upperExtension D φ) x := by
  let A : ℂ → E := sectionMap x L
  let V : Set ℂ := A ⁻¹' ball q R
  let W : Set ℂ := V ∩ A ⁻¹' D
  let f : ℂ → EReal := φ ∘ A
  let g : ℂ → EReal := upperExtension D φ ∘ A
  have hA : Continuous A := (sectionMap_isometry x L).continuous
  have hVo : IsOpen V := isOpen_ball.preimage hA
  have hWo : IsOpen W := hVo.inter (hD.preimage hA)
  have hWV : W ⊆ V := inter_subset_left
  have h0V : (0 : ℂ) ∈ V := by simpa [V, A, sectionMap] using hxB
  have h0W : (0 : ℂ) ∈ W := ⟨h0V, by simpa [A, sectionMap] using hxD⟩
  have hVconv : Convex ℝ V := by
    have hc : Convex ℝ ((fun z : E => x + z) ⁻¹' ball q R) :=
      (convex_ball q R).translate_preimage_right x
    have hh := hc.linear_preimage (L.toLinearMap.restrictScalars ℝ)
    change Convex ℝ ((fun z : ℂ => x + L z) ⁻¹' ball q R)
    exact hh
  have hVconn : IsConnected V := hVconv.isConnected ⟨0, h0V⟩
  have hVG : V ⊆ A ⁻¹' G := fun z hz => hB hz
  obtain ⟨p, hpPSH, hpfin, hppole⟩ := h x L V hVo hVconn hVG ⟨0, h0W⟩
  have hR : 0 < R := lt_of_le_of_lt dist_nonneg hxB
  have hVbound : V ⊆ closedBall (0 : ℂ) (2 * R) := by
    intro z hz
    have hzB : dist (A z) q < R := hz
    have hxb : dist x q < R := hxB
    have hd' := dist_triangle (A z) q x
    have he : dist (A z) x = ‖z‖ := by simp [A, sectionMap, dist_eq_norm]
    rw [he, dist_comm q x] at hd'
    change dist z 0 ≤ 2 * R
    rw [dist_zero_right]
    linarith
  obtain ⟨N, _, hN⟩ := hpPSH.compact_bound (isCompact_closedBall (0 : ℂ) (2 * R)) (subset_univ _)
  let u : ℂ → EReal := fun z => p z - (N : EReal)
  have huPSH : IsPSHOn u V := by
    have hh := (hpPSH.mono (subset_univ V)).add (isPSHOn_const ((-N : ℝ) : EReal) (EReal.coe_lt_top _) V)
    simpa [u, sub_eq_add_neg] using hh
  have hu0 (z : ℂ) (hz : z ∈ V) : u z ≤ 0 := EReal.sub_nonpos.mpr (hN z (hVbound hz))
  have hupole (z : ℂ) (hz : z ∈ V \ W) : u z = ⊥ := by
    have hzd : z ∈ V \ A ⁻¹' D := ⟨hz.1, fun h => hz.2 ⟨hz.1, h⟩⟩
    simp [u, hppole z hzd]
  have hufin : ∀ᵐ z ∂complexVolume ℂ, z ∈ W → u z ≠ ⊥ := by
    filter_upwards [hpPSH.ae_ne_bot_univ (complexVolume ℂ) hpfin] with z hz hzW
    simpa [u, sub_eq_add_neg, EReal.add_eq_bot_iff] using hz
  have hfPSH : IsPSHOn f W := by
    have ha := hp.affine x L.toContinuousLinearMap
    apply ha.mono
    intro z hz
    exact hz.2
  have hfM (z : ℂ) (hz : z ∈ W) : f z ≤ (M : EReal) := by
    have he := upperExtension_eq_on hp.1 hz.2
    exact (le_of_eq he.symm).trans (hM (A z) hz.1)
  have hline : IsPSHOn (upperExtension W f) V :=
    upperExtension_psh_of_pole hVo hWo hWV hfPSH huPSH hfM hu0 hupole hufin
  have hgusc : UpperSemicontinuous g := (upperSemicontinuous_upperExtension D φ).comp hA
  have hlinele : ∀ z, upperExtension W f z ≤ g z :=
    upperExtension_le_of_usc_majorant hgusc (fun z hz => by
      have he := upperExtension_eq_on hp.1 hz.2
      exact le_of_eq he.symm)
  have hL (z : ℂ) : L z = z • L 1 := by
    simpa using L.map_smul z (1 : ℂ)
  have hdisc : ∀ a : ℂ, ‖a‖ ≤ 1 → (0 : ℂ) + a • w ∈ V := by
    intro a ha
    change x + L ((0 : ℂ) + a • w) ∈ ball q R
    rw [zero_add, hL (a • w)]
    exact hd a ha
  have hlineM (z : ℂ) (hz : z ∈ V) : upperExtension W f z ≤ (M : EReal) :=
    (hlinele z).trans (hM (A z) hz)
  have hmean := hline.2.2 0 w hdisc M (fun a ha => hlineM _ (hdisc a ha))
  have hcenter : upperExtension W f 0 = upperExtension D φ x := by
    rw [upperExtension_eq_on hfPSH.1 h0W, upperExtension_eq_on hp.1 hxD]
    simp [f, A, sectionMap]
  have hpoint (a : Circle) : deficit M g ((a : ℂ) • w) ≤
      deficit M (upperExtension W f) (0 + (a : ℂ) • w) := by
    have hh := hlinele ((a : ℂ) • w)
    simp only [zero_add, deficit]
    change ((M : EReal) - g ((a : ℂ) • w)).toENNReal ≤
      ((M : EReal) - upperExtension W f ((a : ℂ) • w)).toENNReal
    exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl hh)
  have hle := (lintegral_mono hpoint).trans hmean
  have hcdef : deficit M (upperExtension W f) 0 = deficit M (upperExtension D φ) x := by
    simp only [deficit, hcenter]
  rw [hcdef] at hle
  have heq : (fun a : Circle => deficit M g ((a : ℂ) • w)) =
      (fun a : Circle => deficit M (upperExtension D φ) (x + ((a : ℂ) • w) • L 1)) := by
    funext a
    simp only [deficit]
    change ((M : EReal) - upperExtension D φ (x + L ((a : ℂ) • w))).toENNReal = _
    rw [hL ((a : ℂ) • w)]
  rw [← heq]
  exact hle

/-- At an original point, the upper extension satisfies the submean inequality in every complex
direction on a disc contained in a uniformly bounded ambient ball. -/
theorem directional_mean_at_original (h : LineDefects D G) (hD : IsOpen D)
    (hp : IsPSHOn φ D) {q x v : E} {R M : ℝ}
    (hB : ball q R ⊆ G) (hxD : x ∈ D) (hxB : x ∈ ball q R)
    (hM : ∀ z ∈ ball q R, upperExtension D φ z ≤ (M : EReal))
    (hd : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • v ∈ ball q R) :
    (∫⁻ a : Circle, deficit M (upperExtension D φ) (x + (a : ℂ) • v) ∂circleLaw) ≤
      deficit M (upperExtension D φ) x := by
  by_cases hv : v = 0
  · subst v
    simp [deficit]
  · let c : ℂ := (‖v‖ : ℂ)
    have hc : c ≠ 0 := by simp [c, norm_ne_zero_iff.mpr hv]
    let e : E := c⁻¹ • v
    have he : ‖e‖ = 1 := by
      simp [e, norm_smul, norm_inv, c, Complex.norm_real, norm_ne_zero_iff.mpr hv]
    let L : ℂ →ₗᵢ[ℂ] E := LinearIsometry.toSpanSingleton ℂ E he
    have hcv : c • L 1 = v := by
      simp [L, e, smul_smul, hc]
    have hrep (a : ℂ) : (a • c) • L 1 = a • v := by
      change (a * c) • L 1 = a • v
      rw [← smul_smul, hcv]
    have hh := line_mean_at_original h hD hp hB hxD hxB hM L c
      (fun a ha => by rw [hrep]; exact hd a ha)
    simpa only [hrep] using hh

end OTConverse
