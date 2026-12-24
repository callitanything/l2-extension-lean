module

public import KahlerExtension.Foundations.Levi.LeviRules
public import KahlerExtension.Foundations.Potentials.Newton
public import KahlerExtension.Foundations.Averages.ScalarParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

/-!
# Smooth representatives of weakly pluriharmonic functions

For Theorem 1.2(b). Integration by parts for the Levi form is proved on open sets. A
locally integrable function whose distributional Levi form is zero agrees almost
everywhere with a smooth function, by Weyl's lemma.
-/

public section

set_option linter.unusedSectionVars false

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

section Pluriharmonic

variable {V : Set E} {f g : E → ℝ}

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- Functions that agree in a neighborhood of `x` have the same Levi form at `x`. -/
theorem leviValue_congr_nhds {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) (v : E) :
    leviValue f x v = leviValue g x v := by
  unfold leviValue secondReal
  rw [h.fderiv.fderiv_eq]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Levi form of `g` vanishes at every point outside the closed support of `g`. -/
theorem leviValue_eq_zero_of_notMem {x : E} (hx : x ∉ tsupport g) (v : E) :
    leviValue g x v = 0 := by
  have h : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hx
  rw [leviValue_congr_nhds h, leviValue_const]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a function of class `C²` and a fixed direction `v`, the Levi form in the direction `v` is
a continuous function of the point. -/
theorem continuous_leviValue (hg : ContDiff ℝ 2 g) (v : E) :
    Continuous (fun z => leviValue g z v) := by
  have hH : Continuous (fderiv ℝ (fderiv ℝ g)) :=
    (hg.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  unfold leviValue secondReal
  fun_prop

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a compactly supported function and a fixed direction `v`, the Levi form in the direction
`v` has compact support as a function of the point. -/
theorem hasCompactSupport_leviValue (hc : HasCompactSupport g) (v : E) :
    HasCompactSupport (fun z => leviValue g z v) := by
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport g)
  intro z hz
  by_contra hn
  exact hz (leviValue_eq_zero_of_notMem hn v)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Local smooth functions have global representatives near a compact set. -/
theorem exists_smooth_global (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) {K : Set E}
    (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ ∀ x ∈ K, F =ᶠ[𝓝 x] f := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨F, hF, -, -, -, h⟩ :=
    ContDiffOn.exists_contDiff_eventuallyEq_on_isCompact (n := ⊤) hf hK hV hKV
  exact ⟨F, hF, h⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- For a function smooth on an open set `V` and a fixed direction `v`, the Levi form in the
direction `v` is continuous on `V`. -/
theorem continuousOn_leviValue (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) (v : E) :
    ContinuousOn (fun z => leviValue f z v) V := by
  intro x hx
  obtain ⟨F, hF, h⟩ := exists_smooth_global hV hf isCompact_singleton (singleton_subset_iff.2 hx)
  apply ContinuousAt.continuousWithinAt
  apply (continuous_leviValue (hF.of_le (by simp)) v).continuousAt.congr
  filter_upwards [(h x rfl).eventuallyEq_nhds] with y hy
  exact leviValue_congr_nhds hy v

/-- Integration by parts for functions smooth on an open set. -/
theorem integral_levi_parts_on (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V)
    (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ V) (v : E) :
    ∫ z, f z * leviValue g z v ∂complexVolume E =
      ∫ z, g z * leviValue f z v ∂complexVolume E := by
  obtain ⟨F, hF, h⟩ := exists_smooth_global hV hf hc.isCompact hs
  have h1 : (fun z => f z * leviValue g z v) = fun z => F z * leviValue g z v := by
    funext z
    by_cases hz : z ∈ tsupport g
    · rw [(h z hz).self_of_nhds]
    · simp [leviValue_eq_zero_of_notMem hz]
  have h2 : (fun z => g z * leviValue f z v) = fun z => g z * leviValue F z v := by
    funext z
    by_cases hz : z ∈ tsupport g
    · rw [leviValue_congr_nhds (h z hz)]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [h1, h2]
  exact (integral_levi_parts (hF.of_le (by simp)) hg hc v).symm

/-- Let `w` be locally integrable on `V`, and let `g` be of class `C²` with compact support in
`V`. The product of `w` with the Levi form of `g` in a fixed direction is integrable on the whole
space. -/
theorem integrable_mul_levi {w : E → ℝ} (hw : LocallyIntegrableOn w V (complexVolume E))
    (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ V) (v : E) :
    Integrable (fun z => w z * leviValue g z v) (complexVolume E) := by
  obtain ⟨C, hC⟩ := (continuous_leviValue hg v).bounded_above_of_compact_support
    (hasCompactSupport_leviValue hc v)
  have h1 : IntegrableOn w (tsupport g) (complexVolume E) :=
    hw.integrableOn_compact_subset hs hc.isCompact
  have h2 : IntegrableOn (fun z => w z * leviValue g z v) (tsupport g) (complexVolume E) :=
    h1.mul_bdd (continuous_leviValue hg v).aestronglyMeasurable (Eventually.of_forall hC)
  apply h2.integrable_of_forall_notMem_eq_zero
  intro z hz
  rw [leviValue_eq_zero_of_notMem hz, mul_zero]

/-- The product of a locally integrable function on `V` with a continuous function that has
compact support in `V` is integrable on the whole space. -/
theorem integrable_mul_test {w : E → ℝ} (hw : LocallyIntegrableOn w V (complexVolume E))
    (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ V) :
    Integrable (fun z => w z * g z) (complexVolume E) := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hc
  have h1 : IntegrableOn w (tsupport g) (complexVolume E) :=
    hw.integrableOn_compact_subset hs hc.isCompact
  have h2 : IntegrableOn (fun z => w z * g z) (tsupport g) (complexVolume E) :=
    h1.mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hC)
  apply h2.integrable_of_forall_notMem_eq_zero
  intro z hz
  rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

/-- Weyl's lemma for the Levi form: a locally integrable function whose distributional Levi
form vanishes is almost everywhere a smooth function with vanishing Levi form. -/
theorem exists_pluriharmonic_representative (hV : IsOpen V) {w : E → ℝ}
    (hw : LocallyIntegrableOn w V (complexVolume E))
    (h0 : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ V → ∀ v,
      ∫ z, w z * leviValue g z v ∂complexVolume E = 0) :
    ∃ H : E → ℝ, ContDiffOn ℝ ∞ H V ∧ w =ᵐ[(complexVolume E).restrict V] H ∧
      ∀ z ∈ V, ∀ v, leviValue H z v = 0 := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  let Ω : TopologicalSpace.Opens E := ⟨V, hV⟩
  let b := stdOrthonormalBasis ℂ E
  have hharm : TauCeti.WeaklyHarmonicOn (complexVolume E) Ω w := by
    rw [TauCeti.weaklyHarmonicOn_iff]
    refine ⟨hw, fun φ => ?_⟩
    have h1 : (fun x => (Laplacian.laplacian (φ : E → ℝ)) x • w x) =
        fun x => 4 * ∑ j, w x * leviValue φ x (b j) := by
      funext x
      rw [laplacian_eq_sum_levi b, ← Finset.mul_sum, smul_eq_mul]
      ring
    have hφ : ContDiff ℝ ∞ (φ : E → ℝ) := φ.contDiff
    rw [h1, integral_const_mul, integral_finsetSum _ (fun j _ =>
      integrable_mul_levi hw (hφ.of_le (by simp)) φ.hasCompactSupport φ.tsupport_subset (b j))]
    simp [h0 φ hφ φ.hasCompactSupport φ.tsupport_subset]
  obtain ⟨H, hH, hwH⟩ := hharm.exists_harmonicOnNhd_ae_eq
  have hHs : ContDiffOn ℝ ∞ H V := harmonic_contDiffOn hV hH
  refine ⟨H, hHs, hwH, ?_⟩
  intro z hz v
  have hc := continuousOn_leviValue hV hHs v
  have hae := hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hc.locallyIntegrableOn (μ := complexVolume E) hV.measurableSet) (fun g hg hgc hgs => by
      have h1 := integral_levi_parts_on hV hHs (hg.of_le (by simp)) hgc hgs v
      simp only [smul_eq_mul]
      rw [← h1, ← h0 g hg hgc hgs v]
      apply integral_congr_ae
      filter_upwards [(ae_restrict_iff' hV.measurableSet).1 hwH] with y hy
      by_cases hyV : y ∈ V
      · rw [hy hyV]
      · rw [leviValue_eq_zero_of_notMem (fun h => hyV (hgs h)), mul_zero, mul_zero])
  have h2 : (fun z => leviValue H z v) =ᵐ[(complexVolume E).restrict V] fun _ => 0 := by
    rw [EventuallyEq, ae_restrict_iff' hV.measurableSet]
    exact hae
  exact Measure.eqOn_open_of_ae_eq h2 hV hc continuousOn_const hz

end Pluriharmonic

end KahlerExtension
