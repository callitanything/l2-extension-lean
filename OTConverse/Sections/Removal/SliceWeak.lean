module

public import OTConverse.Basic.Properties
public import OTConverse.Plane.Removal.WeakCR
public import OTConverse.Sections.Removal.Slices

/-! # The weak equation on a complex-line slice -/

public section
noncomputable section

open Metric Set MeasureTheory Filter Topology KahlerExtension
open scoped ENNReal InnerProductSpace ContDiff

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D G : Set E}

/-- The sliced integral of a compact test vanishes on any line whose square integral is finite. -/
theorem line_slice_weak_integral (h : LineDefects D G) (hD : IsOpen D)
    {x : E} {r s : ℝ} (hsr : s < r) (hsG : ball x r ⊆ G)
    (L : ℂ →ₗᵢ[ℂ] E) (a : E) {f ψ : E → ℂ}
    (hf : DifferentiableOn ℂ f (ball x r ∩ D))
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ ball x s)
    (hfin : (∫⁻ t in (sectionMap a L ⁻¹' closedBall x s) ∩ (sectionMap a L ⁻¹' D),
      ENNReal.ofReal (‖f (sectionMap a L t)‖ ^ 2) ∂complexVolume ℂ) < (⊤ : ℝ≥0∞))
    (c : ℂ) :
    (∫ t : ℂ, (ball x r ∩ D).indicator f (sectionMap a L t) *
      barD ψ (sectionMap a L t) (L c) ∂complexVolume ℂ) = 0 := by
  let Q := sectionMap a L
  let V : Set ℂ := Q ⁻¹' ball x s
  let H : Set ℂ := Q ⁻¹' D
  let f' : ℂ → ℂ := f ∘ Q
  let ψ' : ℂ → ℂ := ψ ∘ Q
  have hQ : Continuous Q := (sectionMap_isometry a L).continuous
  have hV : IsOpen V := isOpen_ball.preimage hQ
  have hH : IsOpen H := hD.preimage hQ
  have hVG : V ⊆ Q ⁻¹' G := by
    intro t ht
    apply hsG
    exact ball_subset_ball (le_of_lt hsr) ht
  have hVC : V ⊆ Q ⁻¹' closedBall x s := by
    intro t ht
    exact ball_subset_closedBall ht
  have hf' : DifferentiableOn ℂ f' (V ∩ H) := by
    have hQd : Differentiable ℂ Q := (L.toContinuousLinearMap.differentiable).const_add a
    apply hf.comp hQd.differentiableOn
    intro t ht
    exact ⟨ball_subset_ball (le_of_lt hsr) ht.1, ht.2⟩
  have hi' : SquareIntegrableUpTo (complexVolume ℂ) H V f' := by
    intro A hA hAV
    have hsub : A ∩ H ⊆ (Q ⁻¹' closedBall x s) ∩ H :=
      inter_subset_inter_left H (hAV.trans hVC)
    exact lt_of_le_of_lt (lintegral_mono_set hsub) hfin
  have hψ' : ContDiff ℝ 1 ψ' := by
    have hQd : ContDiff ℝ 1 Q := contDiff_const.add (L.toContinuousLinearMap.restrictScalars ℝ).contDiff
    exact hψ.comp hQd
  have hsupp : tsupport ψ' ⊆ Q ⁻¹' tsupport ψ := tsupport_comp_subset_preimage ψ hQ
  have hψ'c : HasCompactSupport ψ' :=
    (compact_section_preimage a L hψc).of_isClosed_subset (isClosed_tsupport _) hsupp
  have hψ'V : tsupport ψ' ⊆ V := hsupp.trans (preimage_mono hψs)
  have hbar (t : ℂ) : barD ψ' t c = barD ψ (Q t) (L c) := by
    exact barD_comp_affine a L.toContinuousLinearMap t c (hψ.differentiable (by norm_num) (Q t))
  have heq : (fun t : ℂ => (ball x r ∩ D).indicator f (Q t) * barD ψ (Q t) (L c)) =
      (fun t : ℂ => (V ∩ H).indicator f' t * barD ψ' t c) := by
    funext t
    rw [hbar]
    by_cases ht : t ∈ V
    · have htB : Q t ∈ ball x r := ball_subset_ball (le_of_lt hsr) ht
      by_cases htD : Q t ∈ D <;> simp [htB, htD, ht, H, f', Q, Set.indicator_of_mem, Set.indicator_of_notMem]
    · have hnot : t ∉ tsupport ψ' := fun hts => ht (hψ'V hts)
      have hz : barD ψ' t c = 0 := barD_of_eventually_zero (notMem_tsupport_iff_eventuallyEq.mp hnot) c
      rw [hbar] at hz
      simp [hz]
  rw [heq]
  by_cases hne : (V ∩ H).Nonempty
  · have hconn : IsConnected V := (convex_line_preimage L a (convex_ball x s)).isConnected
      (hne.mono inter_subset_left)
    have hp : IsPluripolar (V \ H) := h a L V hV hconn hVG hne
    have hw := weakCR_polar_proof hH hV hp hf' hi'
    exact hw.2 ψ' hψ' hψ'c hψ'V c
  · have hempty : V ∩ H = ∅ := not_nonempty_iff_eq_empty.mp hne
    simp [hempty]

end OTConverse
