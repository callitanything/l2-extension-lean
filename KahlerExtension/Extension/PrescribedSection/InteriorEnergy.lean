module

public import KahlerExtension.Extension.PrescribedSection.EuclideanInner
public import KahlerExtension.Extension.PrescribedSection.ProductBound

/-!
# From inner energy to a uniform capacity test

Apply the estimate for a square twice in the planar case of
Lemma 3.3. The larger cutoff has Euclidean energy independent
of the smooth test.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D F S : Set E} {T : E → E →L[ℂ] E} {θ g : E → ℝ} {a b : E}
  {K : ℝ} {u χ : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] {n : ℕ}

/-- Let u be a unit Levi test on `S` whose mixed density against T has integral at most M over
`F ∩ D`, where `F ⊆ S` is compact and `F \ D` is a null set. Let χ be a smooth cutoff of index n
as in Lemma 3.1(a), and let θ be a C² cutoff with values in [0, 1] and support in `F` whose
squared complex derivative is at most K |·|². If g is C² with compact support in `S` and equals 1
- χ on the support of θ, then the integral of (θ (1 - χ))² against the Monge–Ampère density of u
is at most 8 (2 · 4⁻ⁿ M + 2 K · 8 e), where e is the Euclidean energy of g. -/
theorem interior_ma_bound {M : ℝ}
    (hF : IsCompact F) (hs : F ⊆ S) (hz : μ (F \ D) = 0)
    (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (T z) v)
    (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) (ht : tsupport θ ⊆ F)
    (hθb : ∀ z, θ z ∈ Icc (0 : ℝ) 1)
    (hd : ∀ z v, Complex.normSq (dzPart (fderiv ℝ θ z) v) ≤ K * ‖v‖ ^ 2) (hK : 0 ≤ K)
    (hu : IsUnitLeviTest S u) (hχ : IsSmoothCutoff D T n χ)
    (hi : IntegrableOn (fun z => planeLevi (T z) a b u z) (F ∩ D) μ)
    (hM : (∫ z in F ∩ D, planeLevi (T z) a b u z ∂μ) ≤ M)
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ S)
    (he : ∀ z ∈ tsupport θ, g z = 1 - χ z) :
    (∫ z, (θ z * (1 - χ z)) ^ 2 * planeMongeAmpere u a b z ∂μ) ≤
      8 * (2 * (((4 : ℝ) ^ n)⁻¹ * M) + 2 * K *
        (8 * (∫ z, planeEnergy (ContinuousLinearMap.id ℂ E) a b (fderiv ℝ g z) (fderiv ℝ g z) ∂μ))) := by
  let f : E → ℝ := fun z => θ z * (1 - χ z)
  have hf : ContDiff ℝ 2 f := hθ.mul (contDiff_const.sub (hχ.1.of_le (by simp)))
  have hfc : HasCompactSupport f := by
    change HasCompactSupport (θ * (1 - χ))
    exact hθc.mul_right
  have hfs : tsupport f ⊆ S := by
    change tsupport (θ * (1 - χ)) ⊆ S
    exact tsupport_mul_subset_left.trans (ht.trans hs)
  have hspec := smoothLeviField_spec hu.1
  have hpos : ∀ z ∈ tsupport f, ∀ v, 0 ≤ formValue (smoothLeviField u z) v := by
    intro z hz v
    rw [hspec.2.2.1]
    exact (hu.2 z (hfs hz)).2 v
  have hfirst := plane_caccioppoli (μ := μ) hspec.1 hspec.2.1 hpos hf hfc hu hfs a b
  have hsecond := cutoff_energy_bound (μ := μ) hF hs hz hp hθ hθc ht hθb hd hu hχ hi hM
  have hthird := inner_bound (μ := μ) hθc.measurableSet hu hg hgc hgs he a b
  have hmul := mul_le_mul_of_nonneg_left hthird (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK)
  change (∫ z, f z ^ 2 * planeMongeAmpere u a b z ∂μ) ≤ _
  change (∫ z, f z ^ 2 * planeLevi (smoothLeviField u z) a b u z ∂μ) ≤ _
  nlinarith [hfirst.2]

end KahlerExtension
