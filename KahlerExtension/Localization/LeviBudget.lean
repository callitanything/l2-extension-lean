module

public import KahlerExtension.Foundations.Averages.LeviUpper
public import KahlerExtension.Foundations.Plane.Uniform
public import KahlerExtension.Foundations.Plane.Square
public import KahlerExtension.Foundations.Levi.LeviRules

/-!
# Uniform local bounds for positive Levi forms

A fixed second cutoff bounds a directional term in the energy
estimate of Proposition 4.1.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {F : Set E} {K : ℝ} {u γ : E → ℝ} {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- Let γ ≥ 0 be a compactly supported C² function equal to one on the compact set F, with Levi
form at most K ‖v‖². For every smooth u with values in [0, 1] and nonnegative Levi form on the
support of γ, the integral over F of the Levi form of u at a unit vector a is at most 2 K times
the measure of the support of γ. -/
theorem compact_levi_integral (hF : IsCompact F) (hγ : ContDiff ℝ 2 γ)
    (hγc : HasCompactSupport γ) (hγ0 : ∀ z, 0 ≤ γ z) (hγF : ∀ z ∈ F, γ z = 1)
    (hK : 0 ≤ K) (hupp : ∀ z v, leviValue γ z v ≤ K * ‖v‖ ^ 2)
    (hu : ContDiff ℝ ∞ u) (hb : ∀ z ∈ tsupport γ, u z ∈ Icc (0 : ℝ) 1)
    (hl : ∀ z ∈ tsupport γ, ∀ v, 0 ≤ leviValue u z v) (a : E) (ha : ‖a‖ = 1) :
    (∫ z in F, leviValue u z a ∂μ) ≤ 2 * K * μ.real (tsupport γ) := by
  let f : E → ℝ := fun z => 1 + u z
  have hf : ContDiff ℝ ∞ f := contDiff_const.add hu
  have hlev (z : E) : leviValue f z a = leviValue u z a := by
    change leviValue (fun z => 1 + u z) z a = _
    rw [leviValue_add contDiffAt_const (hu.of_le (by simp)).contDiffAt, leviValue_const]
    simp
  have hpoint (z : E) (hz : z ∈ tsupport γ) :
      2 * leviValue u z a ≤ leviValue (fun x => f x ^ 2) z a := by
    rw [leviValue_square (hf.of_le (by simp)).contDiffAt, hlev]
    have hh := hl z hz a
    have hfu : 1 ≤ f z := by dsimp [f]; linarith [(hb z hz).1]
    nlinarith [sq_nonneg (fderiv ℝ f z a), sq_nonneg (fderiv ℝ f z (Complex.I • a))]
  have hbound := local_levi_upper (μ := μ) hF hγ hγc hγ0 hγF hK hupp hf
    (M := 2) (fun z hz => by dsimp [f]; constructor <;> linarith [(hb z hz).1, (hb z hz).2])
    a ha (fun z hz => le_trans (mul_nonneg (by norm_num) (hl z hz a)) (hpoint z hz))
  have hsub : F ⊆ tsupport γ := by
    intro z hz
    apply subset_tsupport γ
    change γ z ≠ 0
    rw [hγF z hz]
    norm_num
  have hcont (j : E → ℝ) (hj : ContDiff ℝ 2 j) : Continuous (fun z => leviValue j z a) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hp : ContinuousAt (fun x : E => (x, a)) z := continuousAt_id.prodMk continuousAt_const
    change ContinuousAt ((fun q : E × E => leviValue j q.1 q.2) ∘ (fun x : E => (x, a))) z
    exact ContinuousAt.comp (f := fun x : E => (x, a)) (x := z)
      (leviValue_continuousAt (p := z) hj.contDiffAt a) hp
  have hi : IntegrableOn (fun z => leviValue u z a) F μ := (hcont u (hu.of_le (by simp))).continuousOn.integrableOn_compact hF
  have hi' : IntegrableOn (fun z => leviValue (fun x => f x ^ 2) z a) F μ := (hcont (fun z => f z ^ 2) ((hf.of_le (by simp)).pow 2)).continuousOn.integrableOn_compact hF
  have hcomp := integral_mono_ae (hi.const_mul 2) hi' (by
    filter_upwards [ae_restrict_mem hF.measurableSet] with z hz
    exact hpoint z (hsub hz))
  rw [integral_const_mul] at hcomp
  nlinarith

end KahlerExtension
