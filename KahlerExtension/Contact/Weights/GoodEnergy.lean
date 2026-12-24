module

public import KahlerExtension.Foundations.Averages.LeviUpper
public import KahlerExtension.Contact.Weights.GoodMass
public import KahlerExtension.Cutoffs.DirichletIntegral.LeviEstimate

/-!
# Localized energy of a smooth approximation

In Lemma 6.3 combine the finite-step estimate in Lemma 6.1 with
the upper bound on the transition set. Only one unit derivative
is needed at a time.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {F S : Set E} {θ w f : E → ℝ} {a b : E} {c s K : ℝ}
  {μ : Measure E} [μ.IsAddHaarMeasure] {M : ℝ} {γ : E → ℝ} {H : ℝ}

/-- An energy bound for a smooth function f with 0 ≤ f and nonnegative Levi form on the sets that
enter. The cutoff θ equals 1 on the compact set `S`, the test w has values in [0, s] on the
support of θ, and `F` contains the points of the support of dθ with w ≠ 0. A second cutoff γ
equals 1 on `F`, with f ≤ M on its support. For an orthonormal pair (a, b), the integral of the
squared derivative of f in the direction a, over the points of `S` where the Levi form of w is at
least c |·|², is at most (s K / c) · 4 M² H vol(supp γ). Here K and H bound the Levi forms of θ
and γ from above. -/
theorem plane_energy_on_good (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hS : IsCompact S) (hF : IsCompact F)
    (hc : 0 < c) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) (hθ0 : ∀ z, 0 ≤ θ z)
    (hone : ∀ z ∈ S, θ z = 1) (hθu : ∀ z v, leviValue θ z v ≤ K * ‖v‖ ^ 2)
    (hw : ContDiff ℝ 2 w)
    (hw0 : ∀ z ∈ tsupport θ, w z ∈ Icc (0 : ℝ) s ∧ ∀ v, 0 ≤ leviValue w z v)
    (htr : ∀ z ∈ tsupport (fderiv ℝ θ), w z ≠ 0 → z ∈ F)
    (hγ : ContDiff ℝ 2 γ) (hγc : HasCompactSupport γ)
    (hγ0 : ∀ z, 0 ≤ γ z) (hγF : ∀ z ∈ F, γ z = 1)
    (hH : 0 ≤ H) (hu : ∀ z v, leviValue γ z v ≤ H * ‖v‖ ^ 2)
    (hf : ContDiff ℝ ∞ f)
    (hfp : ∀ z ∈ S ∪ (tsupport θ ∩ tsupport w) ∪ F ∪ tsupport γ, 0 ≤ f z ∧ ∀ v, 0 ≤ leviValue f z v)
    (hbnd : ∀ z ∈ tsupport γ, f z ≤ M) :
    (∫ z in S ∩ leviSuperlevel w c, (fderiv ℝ f z a) ^ 2 ∂μ) ≤
      (s * K / c) * (4 * (M ^ 2 * H * μ.real (tsupport γ))) := by
  obtain ⟨T, hT, hcl, hvalue, hnon⟩ := exists_square_field hf
  let G : Set E := S ∩ leviSuperlevel w c
  let J : E → ℝ := fun z => formValue (T z) a + formValue (T z) b
  have hGc : IsCompact G := hS.of_isClosed_subset
    (hS.isClosed.inter (isClosed_leviSuperlevel hw c)) inter_subset_left
  have hpos (z : E) (hz : z ∈ S ∪ (tsupport θ ∩ tsupport w) ∪ F) (v : E) :
      0 ≤ formValue (T z) v := by
    have hh := hfp z (Or.inl hz)
    exact (hnon z hh.1 v (hh.2 v)).1
  have hmass := plane_mass_on_good (μ := μ) ha hb hab hS hF hc hs hK hθ hθc hθ0
    hone hθu hw hw0 htr hT hcl hpos
  have hform (v : E) : Continuous (fun z => formValue (T z) v) := by
    have hh : Continuous (fun z => T z v) := hT.continuous.clm_apply continuous_const
    exact (continuous_const.inner (𝕜 := ℂ) hh).re
  have hJa : IntegrableOn (fun z => formValue (T z) a) F μ :=
    (hform a).continuousOn.integrableOn_compact hF
  have hJb : IntegrableOn (fun z => formValue (T z) b) F μ :=
    (hform b).continuousOn.integrableOn_compact hF
  have hdc : Continuous (fun z => (fderiv ℝ f z a) ^ 2) :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
  have hdint : IntegrableOn (fun z => (fderiv ℝ f z a) ^ 2) G μ :=
    hdc.continuousOn.integrableOn_compact hGc
  have hJc : Continuous J := (hform a).add (hform b)
  have hJint : IntegrableOn (fun z => 2 * J z) G μ :=
    (continuous_const.mul hJc).continuousOn.integrableOn_compact hGc
  have hfirst : (∫ z in G, (fderiv ℝ f z a) ^ 2 ∂μ) ≤
      2 * ∫ z in G, J z ∂μ := by
    have hh := setIntegral_mono_on hdint hJint hGc.measurableSet (fun z hz => by
      have hfz := hfp z (Or.inl (Or.inl (Or.inl hz.1)))
      have ha' := hnon z hfz.1 a (hfz.2 a)
      have hb' := hnon z hfz.1 b (hfz.2 b)
      change (fderiv ℝ f z a) ^ 2 ≤ 2 * (formValue (T z) a + formValue (T z) b)
      linarith [ha'.2, hb'.1])
    simpa only [integral_const_mul] using hh
  have hfb (z : E) (hz : z ∈ tsupport γ) : f z ∈ Icc (0 : ℝ) M :=
    ⟨(hfp z (Or.inr hz)).1, hbnd z hz⟩
  have hfl (z : E) (hz : z ∈ tsupport γ) (v : E) :
      0 ≤ leviValue (fun x => f x ^ 2) z v := by
    rw [← hvalue z v]
    exact (hnon z (hfb z hz).1 v ((hfp z (Or.inr hz)).2 v)).1
  have huppera := local_levi_upper (μ := μ) hF hγ hγc hγ0 hγF hH hu hf hfb a ha
    (fun z hz => hfl z hz a)
  have hupperb := local_levi_upper (μ := μ) hF hγ hγc hγ0 hγF hH hu hf hfb b hb
    (fun z hz => hfl z hz b)
  have hFbound : (∫ z in F, J z ∂μ) ≤ 2 * (M ^ 2 * H * μ.real (tsupport γ)) := by
    dsimp [J]
    rw [integral_add hJa hJb]
    simp_rw [hvalue]
    linarith
  have hcoeff : 0 ≤ s * K / c := div_nonneg (mul_nonneg hs hK) hc.le
  have hmass' := mul_le_mul_of_nonneg_left hmass (by norm_num : (0 : ℝ) ≤ 2)
  have hFbound' := mul_le_mul_of_nonneg_left hFbound hcoeff
  change (∫ z in G, (fderiv ℝ f z a) ^ 2 ∂μ) ≤ _
  dsimp [G, J] at hmass hmass' hfirst hFbound hFbound'
  nlinarith

end KahlerExtension
