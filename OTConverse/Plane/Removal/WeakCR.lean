module

public import OTConverse.Plane.Removal.LocalizedEnergy
public import OTConverse.Plane.Removal.Plateau
public import OTConverse.Plane.Removal.Pairing
public import OTConverse.Plane.Removal.Direction

/-!
# Weak removability across polar sets

`HasRemovalCutoffs` isolates the analytic hypothesis sufficient for the weak Cauchy–Riemann
equation. For polar sets, `HasRemovalCutoffs.of_polar` supplies the cutoffs. The equation
concerns extension by zero. Recovering a holomorphic representative is a separate step.
-/

public section
noncomputable section

open Complex Metric Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
open KahlerExtension

namespace OTConverse

/-- The missing set admits small-energy cutoffs on every compact set contained in the open set. -/
@[expose] def HasRemovalCutoffs (D B : Set ℂ) : Prop :=
  ∀ K S : Set ℂ, IsCompact K → IsCompact S → K ⊆ S → K ⊆ B \ D → S ⊆ B →
    ∀ η : ℂ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → (∀ z, 0 ≤ η z) →
      tsupport η ⊆ S →
    ∃ χ : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ ∞ (χ n)) ∧
      (∀ n z, χ n z ∈ Icc (0 : ℝ) 1) ∧
      (∀ n z, z ∈ K → z ∉ tsupport (χ n)) ∧
      (∀ᵐ z ∂complexVolume ℂ, z ∈ S → Tendsto (fun n => χ n z) atTop (𝓝 1)) ∧
      Tendsto (fun n => ∫ z, η z * ((fderiv ℝ (χ n) z (1 : ℂ)) ^ 2 +
        (fderiv ℝ (χ n) z (Complex.I • (1 : ℂ))) ^ 2) ∂complexVolume ℂ) atTop (𝓝 0)

/-- Small-energy removal cutoffs imply the weak equation for a locally square-integrable
holomorphic function extended by zero. -/
theorem weakCR_of_removal_cutoffs {D B : Set ℂ} {f : ℂ → ℂ}
    (hD : IsOpen D) (hB : IsOpen B) (hcut : HasRemovalCutoffs D B)
    (hf : DifferentiableOn ℂ f (B ∩ D))
    (hi : SquareIntegrableUpTo (complexVolume ℂ) D B f) :
    WeakCR (complexVolume ℂ) B ((B ∩ D).indicator f) := by
  refine ⟨hi.locallyIntegrableOn_indicator hD hB hf.continuousOn, ?_⟩
  intro ψ hψ hc ht v
  let Q := tsupport ψ
  obtain ⟨θ, hθ, hθc, hθB, hθbound, V, hVo, hQV, hθV⟩ := exists_compact_plateau hc hB ht
  let S := tsupport θ
  let K := S ∩ Dᶜ
  have hKc : IsCompact K := hθc.inter_right hD.isClosed_compl
  have hKS : K ⊆ S := inter_subset_left
  have hKB : K ⊆ B \ D := by
    intro z hz
    exact ⟨hθB hz.1, hz.2⟩
  have hθ0 (z : ℂ) : 0 ≤ θ z := (hθbound z).1
  obtain ⟨φ, hφ, hφb, hφK, hφlim, hφen⟩ :=
    hcut K S hKc hθc hKS hKB hθB θ (hθ.of_le (by simp)) hθc hθ0 (subset_refl S)
  let χ : ℕ → ℂ → ℝ := fun n z => θ z * φ n z
  have hχsmooth (n : ℕ) : ContDiff ℝ ∞ (χ n) := hθ.mul (hφ n)
  have hχc (n : ℕ) : HasCompactSupport (χ n) := hθc.mul_right
  have hχD (n : ℕ) : tsupport (χ n) ⊆ D := by
    intro z hz
    by_contra hzd
    have hzθ : z ∈ S := tsupport_mul_subset_left hz
    have hzφ : z ∈ tsupport (φ n) := tsupport_mul_subset_right hz
    exact hφK n z ⟨hzθ, hzd⟩ hzφ
  have hχeq (n : ℕ) (z : ℂ) (hz : z ∈ Q) : χ n z = φ n z := by
    simp [χ, hθV (hQV hz)]
  have hχbar (n : ℕ) (z : ℂ) (hz : z ∈ Q) :
      barD (fun y => (χ n y : ℂ)) z 1 = barD (fun y => (φ n y : ℂ)) z 1 := by
    apply barD_of_eventuallyEq _ 1
    filter_upwards [hVo.mem_nhds (hQV hz)] with y hy
    simp [χ, hθV hy]
  let ν := (complexVolume ℂ).restrict (B ∩ D)
  let F : ℂ → ℂ := fun z => f z * barD ψ z 1
  let H : ℂ → ℂ := fun z => f z * ψ z
  let d : ℕ → ℂ → ℂ := fun n => Q.indicator (fun z => barD (fun y => (φ n y : ℂ)) z 1)
  have hF : Integrable F ν := hi.integrable_mul_barD hD hf.continuousOn hψ hc ht 1
  have hH : Integrable (fun z => ‖H z‖ ^ 2) ν :=
    hi.integrable_sq_mul hD hf.continuousOn hψ.continuous hc ht
  have hHm : AEStronglyMeasurable H ν :=
    (hf.continuousOn.mul hψ.continuous.continuousOn).aestronglyMeasurable ((hB.inter hD).measurableSet)
  have hθQ : ∀ z ∈ Q, θ z = 1 := fun z hz => hθV (hQV hz)
  obtain ⟨hdm, hdi, hdlim⟩ := localized_barD_energy (fun n => (hφ n).of_le (by simp))
    (hθ.of_le (by simp)) hθc hθ0 hc.measurableSet hθQ hφen
  have herr := integral_product_tendsto_zero hHm hH hdm hdi hdlim
  have hQzero (z : ℂ) (hz : z ∉ Q) : ψ z = 0 ∧ barD ψ z 1 = 0 := by
    have heq : ψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
    exact ⟨image_eq_zero_of_notMem_tsupport hz, barD_of_eventually_zero heq 1⟩
  have hQsubsetS : Q ⊆ S := by
    intro z hz
    apply subset_closure
    change θ z ≠ 0
    rw [hθQ z hz]
    norm_num
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun z => (φ n z : ℂ) * F z) ν :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hφ n).continuous.aestronglyMeasurable).mul hF.aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ z ∂ν, ‖(φ n z : ℂ) * F z‖ ≤ ‖F z‖ := by
    filter_upwards with z
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφb n z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφb n z).2
  have hmain : Tendsto (fun n => ∫ z, (φ n z : ℂ) * F z ∂ν) atTop (𝓝 (∫ z, F z ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖F z‖) hmeas hF.norm hbound
    · filter_upwards [ae_restrict_of_ae hφlim] with z hz
      by_cases hzQ : z ∈ Q
      · simpa using ((Complex.continuous_ofReal.tendsto 1).comp (hz (hQsubsetS hzQ))).mul tendsto_const_nhds
      · have hzF : F z = 0 := by simp [F, (hQzero z hzQ).2]
        simp [hzF]
  have hzero (n : ℕ) :
      Integrable (fun z => (φ n z : ℂ) * F z + H z * d n z) ν ∧
      (∫ z, (φ n z : ℂ) * F z + H z * d n z ∂ν) = 0 := by
    obtain ⟨L, hL⟩ := (hχsmooth n).lipschitzWith_of_hasCompactSupport (hχc n) (by simp)
    have hh := integral_cutoff_product (μ := complexVolume ℂ) hD hB hf hL (hχD n) hψ hc ht (1 : ℂ)
    have heq : (fun z => (φ n z : ℂ) * F z + H z * d n z) =
        (fun z => (χ n z : ℂ) * (f z * barD ψ z 1) + f z * ψ z * barD (fun y => (χ n y : ℂ)) z 1) := by
      funext z
      by_cases hz : z ∈ Q
      · simp [F, H, d, hχeq n z hz, hχbar n z hz, hz]
      · simp [F, H, d, hz, (hQzero z hz).1, (hQzero z hz).2]
    rw [heq]
    exact hh
  have hmainint (n : ℕ) : Integrable (fun z => (φ n z : ℂ) * F z) ν :=
    hF.norm.mono' (hmeas n) (hbound n)
  have herrint (n : ℕ) : Integrable (fun z => H z * d n z) ν := by
    have hh := (hzero n).1.sub (hmainint n)
    convert hh using 1
    ext z
    simp only [Pi.sub_apply]
    ring
  have hsum : Tendsto (fun n => (∫ z, (φ n z : ℂ) * F z ∂ν) + ∫ z, H z * d n z ∂ν)
      atTop (𝓝 ((∫ z, F z ∂ν) + 0)) := hmain.add herr
  have hsumzero : Tendsto (fun n => (∫ z, (φ n z : ℂ) * F z ∂ν) + ∫ z, H z * d n z ∂ν)
      atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    rw [← integral_add (hmainint n) (herrint n), (hzero n).2]
  have hFzero : (∫ z, F z ∂ν) = 0 := by
    simpa using tendsto_nhds_unique hsum hsumzero
  have hvzero : (∫ z, f z * barD ψ z v ∂ν) = 0 := by
    have heq : (fun z => f z * barD ψ z v) = fun z => starRingEnd ℂ v * F z := by
      funext z
      rw [barD_plane_direction]
      dsimp [F]
      ring
    rw [heq, integral_const_mul, hFzero, mul_zero]
  have hid : (fun z => (B ∩ D).indicator f z * barD ψ z v) =
      (B ∩ D).indicator (fun z => f z * barD ψ z v) := by
    funext z
    by_cases hz : z ∈ B ∩ D <;> simp [hz]
  rw [hid, integral_indicator (hB.inter hD).measurableSet]
  exact hvzero

/-- Polar sets satisfy the small-energy cutoff condition. -/
theorem HasRemovalCutoffs.of_polar {D B : Set ℂ} (hp : IsPluripolar (B \ D)) :
    HasRemovalCutoffs D B := by
  intro K S hK hS hk hKB _ η hη hc hη0 hηS
  exact polar_small_energy_cutoffs hK hS hk (hp.mono hKB) hη hc hη0 hηS

/-- A locally square-integrable holomorphic function satisfies the weak equation across a polar
set after extension by zero. -/
theorem weakCR_polar_proof {D B : Set ℂ} {f : ℂ → ℂ}
    (hD : IsOpen D) (hB : IsOpen B) (hp : IsPluripolar (B \ D))
    (hf : DifferentiableOn ℂ f (B ∩ D))
    (hi : SquareIntegrableUpTo (complexVolume ℂ) D B f) :
    WeakCR (complexVolume ℂ) B ((B ∩ D).indicator f) :=
  weakCR_of_removal_cutoffs hD hB (HasRemovalCutoffs.of_polar hp) hf hi

end OTConverse
