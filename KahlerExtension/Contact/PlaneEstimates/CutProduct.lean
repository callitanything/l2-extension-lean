module

public import KahlerExtension.Foundations.Current.ClassicTest
public import KahlerExtension.Foundations.Current.CompactMass
public import KahlerExtension.Foundations.Current.CoeffLocal
public import KahlerExtension.Foundations.Current.TestIntegrable

/-!
# Testing with the modified cutoff

In Lemma 6.1(b), a test function f with compact support in the open set N
is multiplied by 1 - (1 - ζ)², where the support of the cutoff ζ meets N
only in D. The product has compact support in N ∩ D, where the form is closed.
-/

public section

noncomputable section

open Complex Set Filter MeasureTheory Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E}
  {T : E → E →L[ℂ] E} {f : E → ℝ} {N : Set E} {ζ : E → ℝ}

/-- Let T be C¹ and classically closed on the open set `D`, let f be C¹ with compact support in
the open set `N`, and let ζ be C¹ such that its support meets `N` only in `D`. Then the real
two-form of T wedged with the differential of (1 - (1 - ζ)²) f, evaluated on (a, i a, b), is
integrable on `N ∩ D` with integral zero. -/
theorem plane_cutoff_integral (hD : IsOpen D)
    (hT : ContDiffOn ℝ 1 T D) (hc : IsClassicallyClosed D T) (hN : IsOpen N)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ N)
    (hu : ContDiff ℝ 1 ζ) (hs : N ∩ tsupport ζ ⊆ D)
    (a b : E) :
    let Z := fun z => cyclicValue
      (fderiv ℝ (fun x => (1 - (1 - ζ x) ^ 2) * f x) z) (T z) a (I • a) b
    IntegrableOn Z (N ∩ D) μ ∧ (∫ z in N ∩ D, Z z ∂μ) = 0 := by
  dsimp only
  let W := N ∩ D
  let q : E → ℝ := fun x => (1 - (1 - ζ x) ^ 2) * f x
  have hq : ContDiff ℝ 1 q := by
    dsimp [q]
    fun_prop
  have hqf : q = fun x => f x * (1 - (1 - ζ x) ^ 2) := by
    funext x
    dsimp [q]
    ring
  have hqζ : q = fun x => ζ x * ((2 - ζ x) * f x) := by
    funext x
    dsimp [q]
    ring
  have hqsf : tsupport q ⊆ tsupport f := by
    rw [hqf]
    exact tsupport_mul_subset_left
  have hqsζ : tsupport q ⊆ tsupport ζ := by
    rw [hqζ]
    exact tsupport_mul_subset_left
  have hqc : HasCompactSupport q := hfc.of_isClosed_subset (isClosed_tsupport _) hqsf
  have hqW : tsupport q ⊆ W := by
    intro x hx
    exact ⟨hfs (hqsf hx), hs ⟨hfs (hqsf hx), hqsζ hx⟩⟩
  have hW : IsOpen W := hN.inter hD
  have hTW : ContDiffOn ℝ 1 T W := hT.mono inter_subset_right
  have hcW : IsClassicallyClosed W T := by
    intro x hx
    exact hc x hx.2
  have hcoeff : ∀ v w : E, IntegrableOn (fun z => realTwoForm (T z) v w)
      (tsupport q ∩ W) μ := by
    exact (localCoefficients_of_continuous (μ := μ) hW hTW.continuousOn).compact hqc hqW
  have hint := cyclicValue_integrable (μ := μ) (D := W) hq hqc
    (Subset.rfl : tsupport q ⊆ tsupport q) hcoeff a (I • a) b
  have hzero := hcW.exteriorTest_eq_zero (μ := μ) hW hTW hq hqc hqW a (I • a) b
  constructor
  · exact hint
  · exact hzero

end KahlerExtension
