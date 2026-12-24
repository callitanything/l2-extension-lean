module

public import KahlerExtension.Contact.Weights.GoodLower
public import KahlerExtension.Contact.Weights.TransitionUpper
public import KahlerExtension.Foundations.Plane.Stokes

/-!
# A finite step of the plane mass inequality

Allow the region of positivity to depend on the specific test.
For the regularization in Lemma 6.3 it is enough to take that
region compact. The estimate is applied before taking limits.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {F S : Set E} {T : E → E →L[ℂ] E} {θ w : E → ℝ} {a b : E}
  {c s K : ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The mass inequality for a single test w, with cutoff θ and constants s and K as in
`plane_energy_on_good`. Let T be smooth and classically closed on the whole space, and nonnegative
on `S`, on `F` and on the common support of θ and w. For an orthonormal pair (a, b), the integral
of `formValue T a + formValue T b` over the points of `S` where the Levi form of w is at least c
|·|² is at most s K / c times its integral over `F`. -/
theorem plane_mass_on_good (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hS : IsCompact S) (hF : IsCompact F)
    (hc : 0 < c) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) (hθ0 : ∀ z, 0 ≤ θ z)
    (hone : ∀ z ∈ S, θ z = 1) (hθu : ∀ z v, leviValue θ z v ≤ K * ‖v‖ ^ 2)
    (hw : ContDiff ℝ 2 w)
    (hw0 : ∀ z ∈ tsupport θ, w z ∈ Icc (0 : ℝ) s ∧ ∀ v, 0 ≤ leviValue w z v)
    (htr : ∀ z ∈ tsupport (fderiv ℝ θ), w z ≠ 0 → z ∈ F)
    (hT : ContDiff ℝ ∞ T) (hcl : IsClassicallyClosed univ T)
    (hp : ∀ z ∈ S ∪ (tsupport θ ∩ tsupport w) ∪ F, ∀ v, 0 ≤ formValue (T z) v) :
    (∫ z in S ∩ leviSuperlevel w c, (formValue (T z) a + formValue (T z) b) ∂μ) ≤
      (s * K / c) * ∫ z in F, (formValue (T z) a + formValue (T z) b) ∂μ := by
  let J : E → ℝ := fun z => formValue (T z) a + formValue (T z) b
  let G : Set E := S ∩ leviSuperlevel w c
  have hGc : IsCompact G := hS.of_isClosed_subset
    (hS.isClosed.inter (isClosed_leviSuperlevel hw c)) inter_subset_left
  have hGm : MeasurableSet G := hGc.measurableSet
  have hFm : MeasurableSet F := hF.measurableSet
  have hJ : Continuous J := by
    have hform (v : E) : Continuous (fun z => formValue (T z) v) := by
      have hh : Continuous (fun z => T z v) := hT.continuous.clm_apply continuous_const
      exact (continuous_const.inner (𝕜 := ℂ) hh).re
    exact (hform a).add (hform b)
  have hJG : Integrable (G.indicator J) μ :=
    (hJ.continuousOn.integrableOn_compact hGc).integrable_indicator hGm
  have hJF : Integrable (F.indicator J) μ :=
    (hJ.continuousOn.integrableOn_compact hF).integrable_indicator hFm
  have hcompact : IsCompact (tsupport θ ∩ tsupport w) :=
    hθc.inter_right (isClosed_tsupport _)
  have hst := plane_stokes (μ := μ) isOpen_univ (hT.of_le (by simp)).contDiffOn hcl hθ hw hcompact (subset_univ _) a b
  have hU : Integrable (fun z => θ z * planeLevi (T z) a b w z) μ := by
    simpa using hst.1
  have hV : Integrable (fun z => w z * planeLevi (T z) a b θ z) μ := by
    simpa using hst.2.1
  have heq : (∫ z, θ z * planeLevi (T z) a b w z ∂μ) =
      ∫ z, w z * planeLevi (T z) a b θ z ∂μ := by
    simpa using hst.2.2
  have hlower : (8 * c) * ∫ z in G, J z ∂μ ≤
      ∫ z, θ z * planeLevi (T z) a b w z ∂μ := by
    have hh := integral_mono (hJG.const_mul (8 * c)) hU
      (fun z => good_lower ha hb hab hθ0 hone (fun z hz v => (hw0 z hz).2 v)
        (fun z hz v => hp z (Or.inl hz) v) z)
    simpa only [integral_const_mul, integral_indicator hGm] using hh
  have hupper : (∫ z, w z * planeLevi (T z) a b θ z ∂μ) ≤
      (8 * s * K) * ∫ z in F, J z ∂μ := by
    have hh := integral_mono hV (hJF.const_mul (8 * s * K))
      (fun z => transition_upper ha hb hab hs hK hθu (fun z hz => (hw0 z hz).1) htr
        (fun z hz v => hp z (Or.inr hz) v) z)
    simpa only [integral_const_mul, integral_indicator hFm] using hh
  have hh : (8 * c) * ∫ z in G, J z ∂μ ≤ (8 * s * K) * ∫ z in F, J z ∂μ := by
    linarith
  change (∫ z in G, J z ∂μ) ≤ (s * K / c) * ∫ z in F, J z ∂μ
  have hc' : 0 < 8 * c := by positivity
  apply le_of_mul_le_mul_left ?_ hc'
  calc
    _ ≤ (8 * s * K) * ∫ z in F, J z ∂μ := hh
    _ = (8 * c) * ((s * K / c) * ∫ z in F, J z ∂μ) := by
      field_simp

end KahlerExtension
