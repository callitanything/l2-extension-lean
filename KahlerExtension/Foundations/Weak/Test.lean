module

public import KahlerExtension.Foundations.Weak.Bar
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Integrability up to the missing set

For Lemma 3.1(b) of the manuscript the original data must be square integrable
on the intersection of the domain with *every compact subset of the ball*.
Local square integrability only on the punctured open set would not suffice.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E]

/-- The square-integrability condition up to the hole in Lemma 3.1(b). -/
def SquareIntegrableUpTo (μ : Measure E) (D B : Set E) (h : E → ℂ) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ B →
    (∫⁻ z in K ∩ D, ENNReal.ofReal (‖h z‖ ^ 2) ∂μ) < ∞

variable [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {D B : Set E} {h ψ : E → ℂ}

omit [NormedSpace ℂ E] [μ.IsAddHaarMeasure] in
/-- Let `D` be open, and let `h` be continuous on `B ∩ D` and square integrable on `K ∩ D` for
every compact `K ⊆ B`. The real function `‖h‖²` is integrable on `K ∩ D` for every compact
`K ⊆ B`. -/
theorem SquareIntegrableUpTo.integrableOn_sq (hint : SquareIntegrableUpTo μ D B h)
    (hD : IsOpen D) (hh : ContinuousOn h (B ∩ D))
    {K : Set E} (hK : IsCompact K) (hKB : K ⊆ B) :
    IntegrableOn (fun z => ‖h z‖ ^ 2) (K ∩ D) μ := by
  have hm : MeasurableSet (K ∩ D) := hK.measurableSet.inter hD.measurableSet
  have hh' : ContinuousOn h (K ∩ D) := hh.mono (inter_subset_inter_left D hKB)
  refine ⟨(hh'.norm.pow 2).aestronglyMeasurable hm, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg ‖h x‖)).2
  exact hint K hK hKB

omit [NormedSpace ℂ E] in
/-- Let `D` be open, and let `h` be continuous on `B ∩ D` and square integrable on `K ∩ D` for
every compact `K ⊆ B`. The function `h` is integrable on `K ∩ D` for every compact `K ⊆ B`. -/
theorem SquareIntegrableUpTo.integrableOn (hint : SquareIntegrableUpTo μ D B h)
    (hD : IsOpen D) (hh : ContinuousOn h (B ∩ D))
    {K : Set E} (hK : IsCompact K) (hKB : K ⊆ B) :
    IntegrableOn h (K ∩ D) μ := by
  have hm : MeasurableSet (K ∩ D) := hK.measurableSet.inter hD.measurableSet
  have hh' : ContinuousOn h (K ∩ D) := hh.mono (inter_subset_inter_left D hKB)
  have hs := hint.integrableOn_sq hD hh hK hKB
  have hc : IntegrableOn (fun _ : E => (1 : ℝ)) (K ∩ D) μ :=
    integrableOn_const (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_left) hK.measure_lt_top))
  apply (hs.add hc).mono' (hh'.aestronglyMeasurable hm)
  filter_upwards with x
  change ‖h x‖ ≤ ‖h x‖ ^ 2 + 1
  nlinarith [sq_nonneg (‖h x‖ - 1)]

omit [NormedSpace ℂ E] [μ.IsAddHaarMeasure] in
/-- Let `D` be open, and let `h` be continuous on `B ∩ D` and square integrable on `K ∩ D` for
every compact `K ⊆ B`. For every continuous `ψ` with compact support in `B`, the function `‖h ψ‖²`
is integrable on `B ∩ D`. -/
theorem SquareIntegrableUpTo.integrable_sq_mul (hint : SquareIntegrableUpTo μ D B h)
    (hD : IsOpen D) (hh : ContinuousOn h (B ∩ D))
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (ht : tsupport ψ ⊆ B) :
    IntegrableOn (fun x => ‖h x * ψ x‖ ^ 2) (B ∩ D) μ := by
  let K := tsupport ψ
  have hk : IsCompact K := hc
  have hm : MeasurableSet (K ∩ D) := hk.measurableSet.inter hD.measurableSet
  have hi := (hint.integrableOn_sq hD hh hk ht).mul_continuousOn_of_subset
    (hψ.norm.pow 2).continuousOn hm hk inter_subset_left
  have hi' : IntegrableOn (fun x => ‖h x * ψ x‖ ^ 2) (K ∩ D) μ := by
    convert hi using 1
    ext x
    simp [mul_pow]
  have hiK : IntegrableOn (fun x => ‖h x * ψ x‖ ^ 2) K (μ.restrict D) := by
    simpa only [IntegrableOn, Measure.restrict_restrict hk.measurableSet] using hi'
  have hiz : ∀ x, x ∉ K → ‖h x * ψ x‖ ^ 2 = 0 := by
    intro x hx
    have hzero : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [hzero]
  have hiD : IntegrableOn (fun x => ‖h x * ψ x‖ ^ 2) D μ :=
    hiK.integrable_of_forall_notMem_eq_zero hiz
  exact hiD.mono_set inter_subset_right

/-- Let `D` be open, and let `h` be continuous on `B ∩ D` and square integrable on `K ∩ D` for
every compact `K ⊆ B`. For every `ψ` of class `C¹` with compact support in `B` and every direction
`v`, the function `h barD ψ` is integrable on `B ∩ D`. -/
theorem SquareIntegrableUpTo.integrable_mul_barD (hint : SquareIntegrableUpTo μ D B h)
    (hD : IsOpen D) (hh : ContinuousOn h (B ∩ D))
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (ht : tsupport ψ ⊆ B)
    (v : E) : IntegrableOn (fun x => h x * barD ψ x v) (B ∩ D) μ := by
  let K := tsupport ψ
  have hk : IsCompact K := hc
  have hm : MeasurableSet (K ∩ D) := hk.measurableSet.inter hD.measurableSet
  have hbar : Continuous (fun x => barD ψ x v) := by
    unfold barD
    exact ((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const).add
      (continuous_const.mul ((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const))
  have hi := (hint.integrableOn hD hh hk ht).mul_continuousOn_of_subset
    hbar.continuousOn hm hk inter_subset_left
  have hiK : IntegrableOn (fun x => h x * barD ψ x v) K (μ.restrict D) := by
    simpa only [IntegrableOn, Measure.restrict_restrict hk.measurableSet] using hi
  have hiz : ∀ x, x ∉ K → h x * barD ψ x v = 0 := by
    intro x hx
    have heq : ψ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [barD_of_eventually_zero heq, mul_zero]
  have hiD : IntegrableOn (fun x => h x * barD ψ x v) D μ :=
    hiK.integrable_of_forall_notMem_eq_zero hiz
  exact hiD.mono_set inter_subset_right

end KahlerExtension
