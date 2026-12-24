module

public import KahlerExtension.Contact.PlaneEstimates.CyclicZero
public import KahlerExtension.Contact.PlaneEstimates.SmoothMass
public import KahlerExtension.Foundations.Current.TestIntegral

/-!
# The plane estimates from smooth tests

For Lemma 6.1 it suffices in the metric application to test smooth
forms against their own trace density. The constant below depends
only on the bounds used to construct the test functions.
-/

public section

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
  {D N F : Set E} {T : E → E →L[ℂ] E} {c s K : ℝ}

/-- Let T be C¹, nonnegative and classically closed on `D`, with finite trace mass on `N ∩ D`, and
suppose that the cutoffs `HasPlaneCutoffs D N` exist. Then the exterior derivative of the
extension by zero, tested against a C² function with compact support in `N`, vanishes on every
triple of vectors. -/
theorem HasPlaneCutoffs.closed (ht : HasPlaneCutoffs D N) (hD : IsOpen D) (hN : IsOpen N)
    (hT : ContDiffOn ℝ 1 T D)
    (hcl : IsClassicallyClosed D T) (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (T z) v)
    (hm : formMass (N ∩ D) T < ⊤)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ N)
    (a b d : E) : exteriorTest (complexVolume E) D T f a b d = 0 := by
  have htrace (v : E) : IntegrableOn (fun z => formValue (T z) v) (N ∩ D) (complexVolume E) :=
    integrableOn_formValue_of_trace hD hN (stdOrthonormalBasis ℂ E) hT.continuousOn hp hm v
  have hi (v w : E) : IntegrableOn (fun z => realTwoForm (T z) v w) (N ∩ D) (complexVolume E) := by
    apply integrable_realTwoForm_of_open (U := univ) isOpen_univ univ_nonempty
    intro v hv
    exact htrace v
  have hcyc (v w t : E) : IntegrableOn
      (fun z => cyclicValue (fderiv ℝ f z) (T z) v w t) D (complexVolume E) :=
    cyclicValue_integrable (hf.of_le (by norm_num)) hfc hfs hi v w t
  have hmix : IsMixedTest (exteriorTest (complexVolume E) D T f) :=
    exteriorTest_isMixed hcyc
  apply hmix.vanish ?_ a b d
  intro v w
  have hz := ht.cyclic_zero hD hN hT hcl hp hm hf hfc hfs v w
  change (∫ z in D, cyclicValue (fderiv ℝ f z) (T z) v (Complex.I • v) w ∂complexVolume E) = 0
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet inter_subset_right]
  · exact hz
  · intro z hz'
    have hzN : z ∉ N := by
      intro hzN
      exact hz'.2 ⟨hzN, hz'.1⟩
    have hzsupport : z ∉ tsupport f := fun hh => hzN (hfs hh)
    simp [fderiv_of_notMem_tsupport ℝ hzsupport, cyclicValue]

/-- In dimension two the mass tests with constants c > 0, s and K, together with the cutoffs for
closedness, give both estimates for smooth forms. The constant is (2 c)⁻¹ · 2 s K and does not
depend on the form. -/
theorem smooth_estimates_of_tests (ht : HasPlaneMassTests D N F c s K)
    (hz : HasPlaneCutoffs D N) (hd : Module.finrank ℂ E = 2) (hN : IsOpen N)
    (hD : IsOpen D) (hF : MeasurableSet F)
    (hc : 0 < c) (hs : 0 ≤ s) (hK : 0 ≤ K) :
    HasSmoothPlaneEstimates D N F
      (ENNReal.ofReal ((2 * c)⁻¹) * ENNReal.ofReal (2 * s * K)) := by
  intro T hT hcl hp
  constructor
  · exact ht.mass hd hD hF hc hs hK (hT.of_le (by simp)) hcl hp
  · intro hm f hf hfc hfs a b d
    exact hz.closed hD hN (hT.of_le (by simp)) hcl hp hm (hf.of_le (by simp)) hfc hfs a b d

end KahlerExtension
