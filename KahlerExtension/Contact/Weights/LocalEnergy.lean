module

public import KahlerExtension.Foundations.Averages.LeviUpper
public import KahlerExtension.Contact.Weights.Window
public import KahlerExtension.Foundations.Levi.SquareLower

/-!
# Local energy using the cutoff chosen for a compact test

This bound may depend on the support of a particular test in Lemma 6.3.
It is used only to choose the index in the plane inequality.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {S : Set E} {f : E → ℝ} {K : ℝ} {U : Set E} {u : E → ℝ} {M : ℝ}
  {ξ : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℂ E] in
/-- The set on which the cutoff of a weight window equals 1 is contained in its support. -/
theorem IsWeightWindow.subset (h : IsWeightWindow U u S ξ M K) : S ⊆ tsupport ξ := by
  intro z hz
  exact subset_tsupport ξ (show ξ z ≠ 0 by rw [h.2.2.2.2.1 z hz]; exact one_ne_zero)

/-- Let ξ be the cutoff of a weight window for the compact set `S`, and let f be smooth with
values in [0, M] on the support of ξ. If the Levi form of f in a unit direction v is nonnegative
there, then the integral over `S` of the squared derivative of f in the direction v is at most 2
M² K vol(supp ξ). -/
theorem IsWeightWindow.local_energy (h : IsWeightWindow U u S ξ M K)
    (hS : IsCompact S) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ z ∈ tsupport ξ, f z ∈ Icc (0 : ℝ) M)
    (v : E) (hv : ‖v‖ = 1)
    (hl : ∀ z ∈ tsupport ξ, 0 ≤ leviValue f z v) :
    (∫ z in S, (fderiv ℝ f z v) ^ 2 ∂μ) ≤ 2 * (M ^ 2 * K * μ.real (tsupport ξ)) := by
  have hsub := h.subset
  obtain ⟨hξ, hξc, _, hξ0, hξ1, _, _, hK, hu⟩ := h
  have he (z : E) (hz : z ∈ tsupport ξ) :=
    sq_deriv_le_levi_square ((hf.contDiffAt (x := z)).of_le (by simp))
      (hb z hz).1 v (hl z hz)
  have hn (z : E) (hz : z ∈ tsupport ξ) :
      0 ≤ leviValue (fun x => f x ^ 2) z v := by nlinarith [he z hz, sq_nonneg (fderiv ℝ f z v)]
  have hm := local_levi_upper (μ := μ) hS hξ hξc hξ0 hξ1 hK hu hf hb v hv hn
  have hd : Continuous (fun z => (fderiv ℝ f z v) ^ 2) :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
  have ht : Continuous (fun z => leviValue (fun x => f x ^ 2) z v) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (leviValue_continuousAt (((hf.pow 2).contDiffAt (x := z)).of_le (by simp)) v).comp
      (f := fun y : E => (y, v)) (by fun_prop)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2))
  rw [← integral_const_mul]
  exact setIntegral_mono_on (hd.continuousOn.integrableOn_compact hS)
    ((continuous_const.mul ht).continuousOn.integrableOn_compact hS) hS.measurableSet
    (fun z hz => he z (hsub hz))

end KahlerExtension
