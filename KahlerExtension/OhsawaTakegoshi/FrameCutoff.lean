module

public import KahlerExtension.OhsawaTakegoshi.NormalFrame
public import KahlerExtension.Foundations.Weak.HolSmooth
public import KahlerExtension.OhsawaTakegoshi.NormalCauchy
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Localizing a datum near an affine hyperplane

For the regular unit hyperplane case of Lemma 2.3. A datum holomorphic
near the closed section is cut off in the normal variable. The error of
the cutoff is divisible by the normal coordinate.
-/

public section

noncomputable section

open Set MeasureTheory Metric Module Topology
open scoped ContDiff ENNReal NNReal ComplexConjugate

namespace KahlerExtension

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] [MeasurableSpace S] [BorelSpace S]

/-- A radial function of the normal coordinate has a differential divisible by the coordinate. -/
theorem barD_radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {w : F → ℂ} {l : F →L[ℂ] ℂ} {x : F} {θ : ℝ → ℝ}
    (hw : HasFDerivAt w l x) (hθ : DifferentiableAt ℝ θ (‖w x‖ ^ 2)) (v : F) :
    barD (fun z => (θ (‖w z‖ ^ 2) : ℂ)) x v =
      ((deriv θ (‖w x‖ ^ 2) : ℝ) : ℂ) * (2 * w x * conj (l v)) := by
  have hN : DifferentiableAt ℝ (fun z => ‖w z‖ ^ 2) x :=
    (hw.differentiableAt.restrictScalars ℝ).norm_sq ℝ
  have hd : HasFDerivAt (discFactor w) (-fderiv ℝ (fun z => ‖w z‖ ^ 2) x) x :=
    hN.hasFDerivAt.const_sub 1
  have hc : HasFDerivAt (fun z => θ (‖w z‖ ^ 2))
      (deriv θ (‖w x‖ ^ 2) • fderiv ℝ (fun z => ‖w z‖ ^ 2) x) x :=
    hθ.hasDerivAt.comp_hasFDerivAt x hN.hasFDerivAt
  have hf := barD_factor hw v
  rw [barD_ofReal hd.differentiableAt, hd.fderiv] at hf
  rw [barD_ofReal hc.differentiableAt, hc.fderiv]
  simp only [neg_apply, smul_apply, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_mul] at hf ⊢
  linear_combination -((deriv θ (‖w x‖ ^ 2) : ℝ) : ℂ) * hf

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℂ S] [MeasurableSpace S] [BorelSpace S] in
/-- Points of the closure projecting outside a neighborhood of the section stay off the plane. -/
theorem IsNormalFrame.exists_gap {D : Set E} {a : E} {L : S →ₗᵢ[ℂ] E} {p : E →L[ℂ] S}
    {l : E →L[ℂ] ℂ} {n : E} (hfr : IsNormalFrame L p l n) (hD : IsCompact (closure D))
    {W : Set S} (hW : IsOpen W) (hDW : sectionMap a L ⁻¹' closure D ⊆ W) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ closure D, p (x - a) ∉ W → r ≤ ‖normalCoord a l x‖ ^ 2 := by
  have hπ : Continuous fun x => p (x - a) := by fun_prop
  have hw : Continuous (normalCoord a l) := by unfold normalCoord; fun_prop
  have hK : IsCompact (closure D ∩ (fun x => p (x - a)) ⁻¹' Wᶜ) :=
    hD.inter_right (hW.isClosed_compl.preimage hπ)
  rcases (closure D ∩ (fun x => p (x - a)) ⁻¹' Wᶜ).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx hxW => ?_⟩
    exact absurd (show x ∈ closure D ∩ (fun x => p (x - a)) ⁻¹' Wᶜ from ⟨hx, hxW⟩)
      (he ▸ notMem_empty x)
  · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne (hw.norm.pow 2).continuousOn
    refine ⟨‖normalCoord a l z‖ ^ 2, ?_, fun x hx hxW => hmin ⟨hx, hxW⟩⟩
    have hz0 : normalCoord a l z ≠ 0 := by
      intro h0
      apply hz.2
      apply hDW
      have hx := hfr.2.2.2.2.2.2.2 (z - a)
      change l (z - a) = 0 at h0
      rw [h0, mul_zero, zero_smul, add_zero] at hx
      change a + L (p (z - a)) ∈ closure D
      rw [← hx, add_sub_cancel]
      exact hz.1
    positivity

/-- Localize the datum near the plane. No equation has been solved yet. -/
theorem IsNormalFrame.exists_cutoff {D : Set E} {a : E} {L : S →ₗᵢ[ℂ] E} {p : E →L[ℂ] S}
    {l : E →L[ℂ] ℂ} {n : E} (hfr : IsNormalFrame L p l n) (hD : IsRegularStrictSublevel D)
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    {W : Set S} (hW : IsOpen W) (hDW : sectionMap a L ⁻¹' closure D ⊆ W)
    {f : S → ℂ} (hf : DifferentiableOn ℂ f W) :
    ∃ h b : E → ℂ, ContDiffOn ℝ ∞ h D ∧ EqOn (h ∘ sectionMap a L) f (sectionMap a L ⁻¹' D) ∧
      ContDiffOn ℝ ∞ b D ∧ (∀ x ∈ D, ∀ v, l v = 0 → barD b x v = 0) ∧
      powerMass (complexVolume E) D (normalCoord a l) u 3 b < ⊤ ∧
      ∀ x ∈ D, ∀ v, barD h x v = normalCoord a l x * (2 * b x * conj (l v)) := by
  obtain ⟨r, hr, hgap⟩ := hfr.exists_gap hD.1 hW hDW
  let w : E → ℂ := normalCoord a l
  let π : E → S := fun x => p (x - a)
  let χ : ℝ → ℝ := fun t => Real.smoothTransition (1 - 2 * t / r)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ1 : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2
  have hχ0 : χ 0 = 1 := by simp [χ]
  have hχz : ∀ t, r / 2 < t → χ t = 0 := by
    intro t ht
    apply Real.smoothTransition.zero_of_nonpos
    have : 1 ≤ 2 * t / r := by rw [le_div_iff₀ hr]; linarith
    linarith
  have hχ1z : ∀ t, r / 2 < t → deriv χ t = 0 := by
    intro t ht
    have : χ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [lt_mem_nhds ht] with s hs using hχz s hs
    rw [this.deriv_eq, deriv_const]
  have hwd (x : E) : HasFDerivAt w l x := normalCoord_hasFDerivAt a l x
  have hws : ContDiff ℝ ∞ w :=
    (l.restrictScalars ℝ).contDiff.comp (contDiff_id.sub contDiff_const)
  have hπs : ContDiff ℝ ∞ π :=
    (p.restrictScalars ℝ).contDiff.comp (contDiff_id.sub contDiff_const)
  have hNs : ContDiff ℝ ∞ fun x => ‖w x‖ ^ 2 := hws.norm_sq ℝ
  have hfs : ContDiffOn ℝ ∞ f W := holomorphic_contDiffOn hW hf
  have hfπ {x : E} (hx : π x ∈ W) : DifferentiableAt ℂ (fun y => f (π y)) x := by
    have h1 : DifferentiableAt ℂ π x :=
      p.differentiableAt.comp x (differentiableAt_id.sub_const a)
    exact (hf.differentiableAt (hW.mem_nhds hx)).comp x h1
  have hfπs {x : E} (hx : π x ∈ W) : ContDiffAt ℝ ∞ (fun y => f (π y)) x :=
    (hfs.contDiffAt (hW.mem_nhds hx)).comp x hπs.contDiffAt
  -- Off the domain of the datum the cutoff vanishes near the point.
  have hoff (θ : ℝ → ℝ) (hθ : ∀ t, r / 2 < t → θ t = 0) {x : E} (hx : x ∈ D) (hxW : π x ∉ W) :
      (fun y => (θ (‖w y‖ ^ 2) : ℂ) * f (π y)) =ᶠ[𝓝 x] 0 := by
    have h1 : r / 2 < ‖w x‖ ^ 2 := by
      have := hgap x (subset_closure hx) hxW
      change r ≤ ‖w x‖ ^ 2 at this
      linarith
    filter_upwards [hNs.continuous.continuousAt.eventually (lt_mem_nhds h1)] with y hy
    simp [hθ _ hy]
  have hsm (θ : ℝ → ℝ) (hθs : ContDiff ℝ ∞ θ) (hθ : ∀ t, r / 2 < t → θ t = 0) :
      ContDiffOn ℝ ∞ (fun y => (θ (‖w y‖ ^ 2) : ℂ) * f (π y)) D := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    by_cases hxW : π x ∈ W
    · exact (Complex.ofRealCLM.contDiff.comp (hθs.comp hNs)).contDiffAt.mul (hfπs hxW)
    · exact contDiffAt_const.congr_of_eventuallyEq (hoff θ hθ hx hxW)
  have hbar (θ : ℝ → ℝ) (hθs : ContDiff ℝ ∞ θ) {x : E} (hxW : π x ∈ W) (v : E) :
      barD (fun y => (θ (‖w y‖ ^ 2) : ℂ) * f (π y)) x v =
        ((deriv θ (‖w x‖ ^ 2) : ℝ) : ℂ) * (2 * w x * conj (l v)) * f (π x) := by
    have h1 : DifferentiableAt ℝ (fun y => (θ (‖w y‖ ^ 2) : ℂ)) x :=
      (Complex.ofRealCLM.contDiff.comp (hθs.comp hNs)).contDiffAt.differentiableAt (by simp)
    rw [barD_mul h1 ((hfπ hxW).restrictScalars ℝ), barD_eq_zero (hfπ hxW), mul_zero, add_zero,
      barD_radial (hwd x) (hθs.contDiffAt.differentiableAt (by simp))]
  refine ⟨fun x => (χ (‖w x‖ ^ 2) : ℂ) * f (π x),
    fun x => ((deriv χ (‖w x‖ ^ 2) : ℝ) : ℂ) * f (π x),
    hsm χ hχ hχz, ?_, hsm _ hχ1 hχ1z, ?_, ?_, ?_⟩
  · intro y _
    have h1 : w (sectionMap a L y) = 0 := hfr.normalCoord_section y
    have h2 : π (sectionMap a L y) = y := by
      change p (a + L y - a) = y
      rw [add_sub_cancel_left, hfr.2.2.1]
    simp [h1, h2, hχ0]
  · intro x hx v hv
    by_cases hxW : π x ∈ W
    · rw [hbar _ hχ1 hxW, hv]
      simp
    · exact barD_of_eventually_zero (hoff _ hχ1z hx hxW) v
  · -- The integrand is continuous on a compact set and vanishes on the rest of the domain.
    let C : Set E := closure D ∩ {x | ‖w x‖ ^ 2 ≤ r / 2}
    have hC : IsCompact C :=
      hD.1.inter_right (isClosed_le hNs.continuous continuous_const)
    have hCW : ∀ x ∈ C, π x ∈ W := by
      intro x hx
      by_contra hxW
      have h1 := hgap x hx.1 hxW
      have h2 : ‖w x‖ ^ 2 ≤ r / 2 := hx.2
      change r ≤ ‖w x‖ ^ 2 at h1
      linarith
    let b : E → ℂ := fun x => ((deriv χ (‖w x‖ ^ 2) : ℝ) : ℂ) * f (π x)
    let J : E → ℝ := fun x => ‖b x‖ ^ 2 * Real.exp (-u x) * discFactor w x ^ 3
    have hbc : ContinuousOn b C :=
      (Complex.continuous_ofReal.comp (hχ1.continuous.comp hNs.continuous)).continuousOn.mul
        (hf.continuousOn.comp hπs.continuous.continuousOn hCW)
    have hdc : Continuous (discFactor w) := continuous_const.sub hNs.continuous
    have hJ : ContinuousOn J C :=
      ((hbc.norm.pow 2).mul (Real.continuous_exp.comp hu.continuous.neg).continuousOn).mul
        (hdc.pow 3).continuousOn
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hJ
    have hfin : complexVolume E D < ⊤ :=
      (measure_mono subset_closure).trans_lt hD.1.measure_lt_top
    change ∫⁻ x in D, ENNReal.ofReal (J x) ∂complexVolume E < ⊤
    refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal M) hD.isOpen.measurableSet
      fun x hx => ?_).trans_lt ?_
    · by_cases hxC : ‖w x‖ ^ 2 ≤ r / 2
      · exact ENNReal.ofReal_le_ofReal
          ((le_abs_self _).trans (hM x ⟨subset_closure hx, hxC⟩))
      · have : J x = 0 := by simp [J, b, hχ1z _ (not_le.mp hxC)]
        simp [this]
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  · intro x hx v
    by_cases hxW : π x ∈ W
    · rw [hbar _ hχ hxW]
      change _ = w x * _
      ring
    · have h1 := (hoff _ hχ1z hx hxW).eq_of_nhds
      rw [barD_of_eventually_zero (hoff _ hχz hx hxW) v]
      simp only [Pi.zero_apply] at h1 ⊢
      rw [h1]
      simp

end KahlerExtension
