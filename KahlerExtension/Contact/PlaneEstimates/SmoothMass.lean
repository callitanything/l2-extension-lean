module

public import KahlerExtension.Contact.PlaneEstimates.Tests
public import KahlerExtension.Foundations.Plane.Stokes
public import KahlerExtension.Contact.PlaneEstimates.MassTransfer

/-!
# The plane mass bound for smooth closed forms

The metric case of Lemma 6.1(a) takes its own trace for the lower
density. In dimension two the normalized trace is four times the sum
of two diagonal entries. An eventual Levi lower bound gives a constant
independent of the testing form.
-/

public section

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
  {D N F : Set E} {T : E → E →L[ℂ] E} {c s K : ℝ}

/-- Lemma 6.1(a) for the trace of a form. In dimension two, let T be C¹, nonnegative and
classically closed on `D`. Given the mass tests with constants c > 0, s and K, the trace mass of T
on `N ∩ D` is at most (2 c)⁻¹ · 2 s K times its trace mass on `F ∩ D`. Both masses may be
infinite. -/
theorem HasPlaneMassTests.mass (ht : HasPlaneMassTests D N F c s K)
    (hd : Module.finrank ℂ E = 2) (hD : IsOpen D) (hF : MeasurableSet F)
    (hc : 0 < c) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hT : ContDiffOn ℝ 1 T D)
    (hcl : IsClassicallyClosed D T) (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (T z) v) :
    formMass (N ∩ D) T ≤
      (ENNReal.ofReal ((2 * c)⁻¹) * ENNReal.ofReal (2 * s * K)) * formMass (F ∩ D) T := by
  obtain ⟨θ, w, hθ, hθcompact, hθnonneg, hθone, hθupper, hw, hlimit⟩ := ht
  let e : Fin 2 ≃ Fin (Module.finrank ℂ E) := finCongr hd.symm
  let B : OrthonormalBasis (Fin 2) ℂ E := (stdOrthonormalBasis ℂ E).reindex e.symm
  let a : E := B 0
  let b : E := B 1
  have ha : ‖a‖ = 1 := B.orthonormal.norm_eq_one 0
  have hb : ‖b‖ = 1 := B.orthonormal.norm_eq_one 1
  have hab : inner ℂ a b = 0 := B.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  let f : E → ℝ := fun z => traceDensity (stdOrthonormalBasis ℂ E) (formValue ∘ T) z
  have hf (z : E) : f z = 4 * (formValue (T z) a + formValue (T z) b) := by
    dsimp [f, traceDensity]
    have hsum : (∑ i : Fin (Module.finrank ℂ E), formValue (T z) (stdOrthonormalBasis ℂ E i)) =
        ∑ i : Fin 2, formValue (T z) (B i) := by
      symm
      simpa [B, e] using (e.sum_comp (fun i => formValue (T z) (stdOrthonormalBasis ℂ E i)))
    rw [hsum, Fin.sum_univ_two, hd]
    norm_num [a, b]
  let U : ℕ → E → ℝ := fun j z => θ z * planeLevi (T z) a b (w j) z
  let V : ℕ → E → ℝ := fun j z => w j z * planeLevi (T z) a b θ z
  have hint (j : ℕ) : Integrable (U j) ((complexVolume E).restrict D) ∧
      Integrable (V j) ((complexVolume E).restrict D) := by
    have hk : IsCompact (tsupport θ ∩ tsupport (w j)) :=
      hθcompact.of_isClosed_subset ((isClosed_tsupport _).inter (isClosed_tsupport _)) inter_subset_left
    exact ⟨(plane_stokes (μ := complexVolume E) hD hT hcl hθ (hw j).1 hk (hw j).2.1 a b).1,
      (plane_stokes (μ := complexVolume E) hD hT hcl hθ (hw j).1 hk (hw j).2.1 a b).2.1⟩
  have heq (j : ℕ) : (∫ z, U j z ∂(complexVolume E).restrict D) =
      ∫ z, V j z ∂(complexVolume E).restrict D := by
    have hk : IsCompact (tsupport θ ∩ tsupport (w j)) :=
      hθcompact.of_isClosed_subset ((isClosed_tsupport _).inter (isClosed_tsupport _)) inter_subset_left
    exact (plane_stokes (μ := complexVolume E) hD hT hcl hθ (hw j).1 hk (hw j).2.1 a b).2.2
  have hplevi (j : ℕ) (z : E) (hz : z ∈ D) (hzt : z ∈ tsupport θ) :
      0 ≤ planeLevi (T z) a b (w j) z := by
    apply planeHessian_nonneg (T z) a b _ (hp z hz)
    intro v
    have hv := (hw j).2.2.1 z hzt |>.2 v
    change 0 ≤ (fderiv ℝ (fderiv ℝ (w j)) z v v +
      fderiv ℝ (fderiv ℝ (w j)) z (Complex.I • v) (Complex.I • v)) / 4 at hv
    linarith
  have hU (j : ℕ) : ∀ᵐ z ∂(complexVolume E).restrict D, 0 ≤ U j z := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    by_cases hzt : z ∈ tsupport θ
    · exact mul_nonneg (hθnonneg z) (hplevi j z hz hzt)
    · have hzθ := image_eq_zero_of_notMem_tsupport hzt
      simp [U, hzθ]
  have hl : ∀ᵐ z ∂((complexVolume E).restrict D).restrict N,
      ∀ᶠ j in atTop, f z ≤ (2 * c)⁻¹ * U j z := by
    rw [Measure.restrict_restrict' hD.measurableSet]
    have hone_closure : ∀ z ∈ closure N, θ z = 1 := by
      have hclosed : IsClosed {z | θ z = 1} := isClosed_eq hθ.continuous continuous_const
      intro z hz
      exact closure_minimal (show N ⊆ {z | θ z = 1} from fun y hy => hθone y hy) hclosed hz
    have hclosure : ∀ᵐ z ∂(complexVolume E).restrict (N ∩ D), z ∈ closure N :=
      ae_restrict_of_ae_restrict_of_subset (inter_subset_left.trans subset_closure)
        (ae_restrict_mem isClosed_closure.measurableSet)
    have hDmem : ∀ᵐ z ∂(complexVolume E).restrict (N ∩ D), z ∈ D :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (ae_restrict_mem hD.measurableSet)
    filter_upwards [hlimit, hclosure, hDmem] with z hz hzN hzD
    filter_upwards [hz] with j hj
    have hlow := planeLevi_lower (T z) a b (hp z hzD) ha hb hab hj
    have hθz := hone_closure z hzN
    have htrace := hf z
    have h2c : 0 < 2 * c := by positivity
    change f z ≤ (2 * c)⁻¹ * (θ z * planeLevi (T z) a b (w j) z)
    rw [hθz, one_mul, ← div_eq_inv_mul]
    apply (le_div_iff₀ h2c).2
    rw [htrace]
    nlinarith
  have hV (j : ℕ) : ∀ᵐ z ∂(complexVolume E).restrict D,
      V j z ≤ (2 * s * K) * F.indicator f z := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hzD
    have hf0 : 0 ≤ f z := by
      rw [hf]
      exact mul_nonneg (by norm_num) (add_nonneg (hp z hzD a) (hp z hzD b))
    by_cases hzθ : z ∈ tsupport (fderiv ℝ θ)
    · have hzθ' : z ∈ tsupport θ := tsupport_fderiv_subset ℝ hzθ
      have hwz := (hw j).2.2.1 z hzθ' |>.1
      by_cases hw0 : w j z = 0
      · change w j z * planeLevi (T z) a b θ z ≤ (2 * s * K) * F.indicator f z
        rw [hw0, zero_mul]
        by_cases hzF : z ∈ F
        · rw [indicator_of_mem hzF]
          exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs) hK) hf0
        · simp [hzF]
      · have hzF : z ∈ F := (hw j).2.2.2 z hzθ hw0
        have hup := planeLevi_upper (T z) a b (hp z hzD) ha hb hab (hθupper z)
        have hL : planeLevi (T z) a b θ z ≤ 2 * K * f z := by
          rw [hf]
          nlinarith
        have hpos : 0 ≤ 2 * K * f z := mul_nonneg (mul_nonneg (by norm_num) hK) hf0
        change w j z * planeLevi (T z) a b θ z ≤ (2 * s * K) * F.indicator f z
        rw [indicator_of_mem hzF]
        calc
          _ ≤ w j z * (2 * K * f z) := mul_le_mul_of_nonneg_left hL hwz.1
          _ ≤ s * (2 * K * f z) := mul_le_mul_of_nonneg_right hwz.2 hpos
          _ = _ := by ring
    · have hsecond : fderiv ℝ (fderiv ℝ θ) z = 0 := fderiv_of_notMem_tsupport ℝ hzθ
      have hL : planeLevi (T z) a b θ z = 0 := by
        simp [planeLevi, planeHessian, cyclicValue, hsecond]
      change w j z * planeLevi (T z) a b θ z ≤ (2 * s * K) * F.indicator f z
      rw [hL, mul_zero]
      by_cases hzF : z ∈ F
      · rw [indicator_of_mem hzF]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs) hK) hf0
      · simp [hzF]
  have hbound := mass_transfer_of_tests (μ := (complexVolume E).restrict D) hF
    (inv_nonneg.mpr (mul_nonneg (by norm_num) hc.le))
    (mul_nonneg (mul_nonneg (by norm_num) hs) hK) hint heq hU hl hV
  rw [Measure.restrict_restrict' hD.measurableSet, Measure.restrict_restrict' hD.measurableSet] at hbound
  exact hbound

end KahlerExtension
