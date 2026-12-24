module

public import KahlerExtension.Contact.PlaneEstimates.CutProduct
public import KahlerExtension.Contact.PlaneEstimates.CutError
public import KahlerExtension.Contact.PlaneEstimates.ErrorTransfer
public import KahlerExtension.Foundations.Plane.UniformEnergy
public import KahlerExtension.Contact.PlaneEstimates.Tests
public import KahlerExtension.Cutoffs.Distance.Trace
public import KahlerExtension.Foundations.Current.OpenMass

/-!
# Removing the plane cutoff on cyclic tests

For Lemma 6.1(b) use the square of the fixed scalar test itself
as the weight in the energy integral. The other factor needs only
the mass of a constant direction.
-/

public section

noncomputable section

open Complex Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D N : Set E} {T : E → E →L[ℂ] E}

/-- Let T be C¹, nonnegative and classically closed on `D`, with finite trace mass on `N ∩ D`, and
suppose that the cutoffs `HasPlaneCutoffs D N` exist. For every C² function f with compact support
in `N`, the integral over `N ∩ D` of the real two-form of T wedged with df, evaluated on (a, i a,
b), is zero. -/
theorem HasPlaneCutoffs.cyclic_zero (ht : HasPlaneCutoffs D N) (hD : IsOpen D) (hN : IsOpen N)
    (hT : ContDiffOn ℝ 1 T D)
    (hcl : IsClassicallyClosed D T) (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (T z) v)
    (hm : formMass (N ∩ D) T < ⊤)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ N)
    (a b : E) :
    (∫ z in N ∩ D, cyclicValue (fderiv ℝ f z) (T z) a (I • a) b ∂complexVolume E) = 0 := by
  obtain ⟨ζ, hζ, hlimit⟩ := ht
  let W := N ∩ D
  let ν := (complexVolume E).restrict W
  have hW : MeasurableSet W := (hN.inter hD).measurableSet
  have htrace (v : E) : Integrable (fun z => formValue (T z) v) ν := by
    exact integrableOn_formValue_of_trace hD hN (stdOrthonormalBasis ℂ E)
      hT.continuousOn hp hm v
  have hi (v w : E) : IntegrableOn (fun z => realTwoForm (T z) v w) W (complexVolume E) := by
    apply integrable_realTwoForm_of_open (U := univ) isOpen_univ univ_nonempty
    intro v hv
    exact htrace v
  let Q : E → ℝ := fun z => cyclicValue (fderiv ℝ f z) (T z) a (I • a) b
  let B : E → ℝ := fun z => formValue (T z) a
  let η : ℕ → E → ℝ := fun j z => (1 - ζ j z) ^ 2
  let Z : ℕ → E → ℝ := fun j z => cyclicValue
    (fderiv ℝ (fun x => (1 - (1 - ζ j x) ^ 2) * f x) z) (T z) a (I • a) b
  let H : ℕ → E → ℝ := fun j z => f z ^ 2 * planeLevi (T z) a b (fun x => ζ j x ^ 2) z
  let M : ℝ := ∫ z in W, |planeLevi (T z) a b (fun x => f x ^ 2) z| ∂complexVolume E
  have hQ : Integrable Q ν := by
    apply cyclicValue_integrable (D := W) (U := univ) (hf.of_le (by norm_num)) hfc (subset_univ _) ?_ a (I • a) b
    intro v w
    simpa using hi v w
  have hB : Integrable B ν := htrace a
  have hB0 : ∀ᵐ z ∂ν, 0 ≤ B z := by
    filter_upwards [ae_restrict_mem hW] with z hz
    exact hp z hz.2 a
  have hZ (j : ℕ) : Integrable (Z j) ν ∧ (∫ z, Z j z ∂ν) = 0 :=
    plane_cutoff_integral hD hT hcl hN (hf.of_le (by norm_num)) hfc hfs
      ((hζ j).1.of_le (by norm_num)) (hζ j).2.1 a b
  have hξc : HasCompactSupport (fun z => f z ^ 2) := by
    apply hfc.of_isClosed_subset (isClosed_tsupport _)
    simpa only [pow_two] using (tsupport_mul_subset_left :
      tsupport (fun z => f z * f z) ⊆ tsupport f)
  have hξs : tsupport (fun z => f z ^ 2) ⊆ N := by
    apply Subset.trans _ hfs
    simpa only [pow_two] using (tsupport_mul_subset_left :
      tsupport (fun z => f z * f z) ⊆ tsupport f)
  have hH (j : ℕ) : Integrable (H j) ν ∧ (∫ z, H j z ∂ν) ≤ M :=
    plane_square_test hD hT hcl hN hi (hf.pow 2) hξc hξs (hζ j).1
      (hζ j).2.1 (fun z hz => ((hζ j).2.2 z hz).1) a b
  have hη (j : ℕ) : AEStronglyMeasurable (η j) ν :=
    (((continuous_const.sub (hζ j).1.continuous).pow 2).aestronglyMeasurable)
  have hηlim : ∀ᵐ z ∂ν, Tendsto (fun j => η j z) atTop (𝓝 0) := by
    filter_upwards [hlimit] with z hz
    simpa [η] using ((show Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) from
      tendsto_const_nhds).sub hz).pow 2
  have herr (j : ℕ) : ∀ᵐ z ∂ν, η j z ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ H j z ∧
      (Z j z - (1 - η j z) * Q z) ^ 2 ≤ 4 * η j z * B z * H j z := by
    filter_upwards [ae_restrict_mem hW] with z hz
    have hbζ := (hζ j).2.2 z hz.1
    have hbound : η j z ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact sq_nonneg _
      · dsimp [η]
        nlinarith [hbζ.1.1, hbζ.1.2, sq_nonneg (ζ j z)]
    have ht := plane_test_error (T z) (hp z hz.2) a b (hζ j).1.contDiffAt
      ((hf.differentiable (by norm_num)) z) hbζ.1.1 hbζ.2 1 (by norm_num) (fun _ => rfl)
    dsimp only at ht
    have hH0 : 0 ≤ H j z := mul_nonneg (sq_nonneg _) (by simpa using ht.1)
    refine ⟨hbound, hH0, ?_⟩
    have hineq := ht.2
    change (Z j z - (1 - η j z) * Q z) ^ 2 ≤
      4 * η j z * (f z ^ 2 * B z) * (1 * planeLevi (T z) a b (fun x => ζ j x ^ 2) z) at hineq
    calc
      _ ≤ 4 * η j z * (f z ^ 2 * B z) * (1 * planeLevi (T z) a b (fun x => ζ j x ^ 2) z) := hineq
      _ = 4 * η j z * B z * H j z := by dsimp [H]; ring
  exact integral_zero_of_energy_error hQ hB hB0 hZ hH hη hηlim herr

end KahlerExtension
