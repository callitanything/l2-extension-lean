module

public import KahlerExtension.Foundations.AffineSection.Volume
public import KahlerExtension.Foundations.ExtensionEstimate
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Continuation from a patch

The original function `f` and its divided difference at `y` continue from the same patch.
The identity theorem extends `F z = (z - y) * G z + f y` across the connected target.
Evaluating at `y` gives agreement throughout the overlap, even if the complement of the
compact set is disconnected.
-/

public section
noncomputable section

open Metric Set Filter Topology MeasureTheory
open scoped ENNReal
open KahlerExtension

namespace OTConverse

/-- Continuation of a function and its divided differences forces agreement at every point. -/
theorem continuation_agrees {U V W K : Set ℂ} {f F : ℂ → ℂ}
    (hV : IsOpen V) (hc : IsConnected V)
    (hW : IsOpen W) (hw : W.Nonempty) (hWV : W ⊆ V)
    (hF : DifferentiableOn ℂ F V) (hFW : EqOn F f W)
    (he : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g U →
      weightedIntegral (complexVolume ℂ) U g (fun _ => 0) < ∞ →
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G V ∧ EqOn G g W)
    (hd : ∀ y ∈ Kᶜ, DifferentiableOn ℂ (dslope f y) U)
    (hi : ∀ y ∈ Kᶜ, weightedIntegral (complexVolume ℂ) U (dslope f y) (fun _ => 0) < ∞) :
    EqOn F f (V ∩ Kᶜ) := by
  intro y hy
  obtain ⟨G, hG, hGW⟩ := he (dslope f y) (hd y hy.2) (hi y hy.2)
  have heq : EqOn F (fun z => (z - y) * G z + f y) V := by
    obtain ⟨w, hwW⟩ := hw
    apply (hF.analyticOnNhd hV).eqOn_of_preconnected_of_eventuallyEq
      (((differentiableOn_id.sub_const y).mul hG).add_const (f y) |>.analyticOnNhd hV)
      hc.isPreconnected (hWV hwW)
    filter_upwards [hW.mem_nhds hwW] with z hz
    change F z = (z - y) * G z + f y
    rw [hFW hz, hGW hz]
    have hh := sub_smul_dslope f y z
    simpa only [smul_eq_mul, sub_add_cancel] using congrArg (fun a : ℂ => a + f y) hh.symm
  simpa using heq hy.1

/-- A divided difference has finite square integral on a bounded set when the original
function does and is complex differentiable at the base point. -/
theorem divided_difference_integrable {U : Set ℂ} {f : ℂ → ℂ} {y : ℂ}
    (hb : Bornology.IsBounded U) (hf : DifferentiableAt ℂ f y)
    (hi : weightedIntegral (complexVolume ℂ) U f (fun _ => 0) < ∞) :
    weightedIntegral (complexVolume ℂ) U (dslope f y) (fun _ => 0) < ∞ := by
  have hc : ContinuousAt (dslope f y) y := continuousAt_dslope_same.mpr hf
  obtain ⟨ε, hε, hnear⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  let C : ℝ := max (‖dslope f y y‖ + 1) (ε⁻¹ * (‖f y‖ + 1))
  have hC : 0 ≤ C := le_trans (by positivity : 0 ≤ ‖dslope f y y‖ + 1) (le_max_left _ _)
  have hbound (z : ℂ) : ‖dslope f y z‖ ≤ C * (‖f z‖ + 1) := by
    by_cases hz : dist z y < ε
    · have hh := hnear hz
      rw [dist_eq_norm] at hh
      have ht := norm_add_le (dslope f y z - dslope f y y) (dslope f y y)
      have hb0 : ‖dslope f y z‖ ≤ ‖dslope f y y‖ + 1 := by
        simp only [sub_add_cancel] at ht
        linarith
      have hhC : ‖dslope f y y‖ + 1 ≤ C := le_max_left _ _
      nlinarith [norm_nonneg (f z)]
    · have hz0 : z ≠ y := by
        intro h
        subst z
        simp at hz
        linarith
      have hdist : ε ≤ ‖z - y‖ := by simpa [dist_eq_norm] using le_of_not_gt hz
      have hinv : ‖z - y‖⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ (lt_of_lt_of_le hε hdist) hε).2 hdist
      rw [dslope_of_ne f hz0, slope_def_module, norm_smul, norm_inv]
      have hs : ‖f z - f y‖ ≤ (‖f z‖ + 1) * (‖f y‖ + 1) := by
        have h := norm_sub_le (f z) (f y)
        nlinarith [norm_nonneg (f z), norm_nonneg (f y), mul_nonneg (norm_nonneg (f z)) (norm_nonneg (f y))]
      calc
        ‖z - y‖⁻¹ * ‖f z - f y‖ ≤ ε⁻¹ * ((‖f z‖ + 1) * (‖f y‖ + 1)) := by
          gcongr
        _ = (ε⁻¹ * (‖f y‖ + 1)) * (‖f z‖ + 1) := by ring
        _ ≤ C * (‖f z‖ + 1) := by gcongr; exact le_max_right _ _
  have hsq (z : ℂ) : ‖dslope f y z‖ ^ 2 ≤ (2 * C ^ 2) * (‖f z‖ ^ 2 + 1) := by
    have hbz := hbound z
    have hn := norm_nonneg (dslope f y z)
    have hn' := norm_nonneg (f z)
    have hs : (‖f z‖ + 1) ^ 2 ≤ 2 * (‖f z‖ ^ 2 + 1) := by nlinarith [sq_nonneg (‖f z‖ - 1)]
    nlinarith [sq_nonneg (C * (‖f z‖ + 1) - ‖dslope f y z‖),
      mul_nonneg (sq_nonneg C) (sub_nonneg.mpr hs)]
  have hm : complexVolume ℂ U < ∞ := hb.measure_lt_top
  have hi' : (∫⁻ z in U, ENNReal.ofReal (‖f z‖ ^ 2) ∂complexVolume ℂ) < ∞ := by
    simpa [weightedIntegral, weightedDensity] using hi
  unfold weightedIntegral
  simp only [weightedDensity, neg_zero, EReal.exp_zero, mul_one]
  calc
    (∫⁻ z in U, ENNReal.ofReal (‖dslope f y z‖ ^ 2) ∂complexVolume ℂ) ≤
        ∫⁻ z in U, ENNReal.ofReal (2 * C ^ 2) * (ENNReal.ofReal (‖f z‖ ^ 2) + 1) ∂complexVolume ℂ := by
      apply lintegral_mono
      intro z
      calc
        ENNReal.ofReal (‖dslope f y z‖ ^ 2) ≤ ENNReal.ofReal ((2 * C ^ 2) * (‖f z‖ ^ 2 + 1)) :=
          ENNReal.ofReal_le_ofReal (hsq z)
        _ = ENNReal.ofReal (2 * C ^ 2) * (ENNReal.ofReal (‖f z‖ ^ 2) + 1) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (sq_nonneg _) (by norm_num)]
          simp
    _ < ∞ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_right _ measurable_const, lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hi', by simpa using hm⟩)

/-- Agreement on the overlap glues a continuation to a holomorphic function off a closed set. -/
theorem continuation_entire_of_divided_differences {U V W K : Set ℂ} {f : ℂ → ℂ}
    (hV : IsOpen V) (hc : IsConnected V)
    (hW : IsOpen W) (hw : W.Nonempty) (hWV : W ⊆ V)
    (hK : IsClosed K) (hKV : K ⊆ V) (hUK : U ⊆ Kᶜ)
    (hf : DifferentiableOn ℂ f Kᶜ)
    (hfi : weightedIntegral (complexVolume ℂ) U f (fun _ => 0) < ∞)
    (he : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g U →
      weightedIntegral (complexVolume ℂ) U g (fun _ => 0) < ∞ →
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G V ∧ EqOn G g W)
    (hi : ∀ y ∈ Kᶜ, weightedIntegral (complexVolume ℂ) U (dslope f y) (fun _ => 0) < ∞) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ EqOn g f Kᶜ := by
  obtain ⟨F, hF, hFW⟩ := he f (hf.mono hUK) hfi
  have hd (y : ℂ) (hy : y ∈ Kᶜ) : DifferentiableOn ℂ (dslope f y) U :=
    ((Complex.differentiableOn_dslope (hK.isOpen_compl.mem_nhds hy)).mpr hf).mono hUK
  have hagree := continuation_agrees hV hc hW hw hWV hF hFW he hd hi
  classical
  let g : ℂ → ℂ := fun z => if z ∈ V then F z else f z
  have hgV : EqOn g F V := by
    intro z hz
    simp [g, hz]
  have hgK : EqOn g f Kᶜ := by
    intro z hz
    by_cases hzV : z ∈ V
    · simpa [g, hzV] using hagree ⟨hzV, hz⟩
    · simp [g, hzV]
  have hcover : V ∪ Kᶜ = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ K
    · exact Or.inl (hKV hz)
    · exact Or.inr hz
  have hg : DifferentiableOn ℂ g (V ∪ Kᶜ) :=
    (hF.congr hgV).union_of_isOpen (hf.congr hgK) hV hK.isOpen_compl
  refine ⟨g, ?_, hgK⟩
  rw [hcover] at hg
  exact differentiableOn_univ.mp hg

/-- A square-integrable function on the complement with no entire extension prevents
continuation from a nonempty open patch. -/
theorem no_continuation_of_nonextendable {U V W K : Set ℂ} {f : ℂ → ℂ}
    (hb : Bornology.IsBounded U)
    (hV : IsOpen V) (hc : IsConnected V)
    (hW : IsOpen W) (hw : W.Nonempty) (hWV : W ⊆ V)
    (hK : IsClosed K) (hKV : K ⊆ V) (hUK : U ⊆ Kᶜ)
    (hf : DifferentiableOn ℂ f Kᶜ)
    (hfi : weightedIntegral (complexVolume ℂ) U f (fun _ => 0) < ∞)
    (hn : ¬ ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ EqOn g f Kᶜ)
    (he : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g U →
      weightedIntegral (complexVolume ℂ) U g (fun _ => 0) < ∞ →
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G V ∧ EqOn G g W) : False := by
  apply hn
  apply continuation_entire_of_divided_differences hV hc hW hw hWV hK hKV hUK hf hfi he
  intro y hy
  exact divided_difference_integrable hb (hf.differentiableAt (hK.isOpen_compl.mem_nhds hy)) hfi

end OTConverse
