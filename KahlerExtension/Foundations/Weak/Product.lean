module

public import KahlerExtension.Foundations.Weak.Parts
public import KahlerExtension.Foundations.Weak.Holomorphic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The cutoff identity before passage to the limit

In Lemma 3.1(b) of the manuscript we integrate the derivative of the product
of a cutoff, a test function and the original holomorphic function. This
form of the identity does not differentiate the zero extension at the hole.
-/

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {D B : Set E} {h ψ : E → ℂ}
  {χ : E → ℝ} {K : ℝ≥0}

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- At a point where the real cutoff `χ` and the test `ψ` are real differentiable and `h` is
complex differentiable, `barD` of the product `χ ψ h` is `χ h barD ψ + h ψ barD χ`. -/
theorem barD_cutoff_product {x : E} (hχ : DifferentiableAt ℝ χ x)
    (hψ : DifferentiableAt ℝ ψ x) (hh : DifferentiableAt ℂ h x) (v : E) :
    barD (fun z => (χ z : ℂ) * ψ z * h z) x v =
      (χ x : ℂ) * (h x * barD ψ x v) + h x * ψ x * barD (fun z => (χ z : ℂ)) x v := by
  have hc : DifferentiableAt ℝ (fun z => (χ z : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hχ
  have hhR : DifferentiableAt ℝ h x := hh.restrictScalars ℝ
  have hp : DifferentiableAt ℝ (fun z => (χ z : ℂ) * ψ z) x := hc.mul hψ
  rw [barD_mul (f := fun z => (χ z : ℂ) * ψ z) (g := h) hp hhR,
    barD_mul hc hψ, barD_eq_zero hh]
  ring

/-- Let `h` be holomorphic on `B ∩ D` for open sets `B` and `D`, let `χ` be Lipschitz with closed
support in `D`, and let `ψ` be of class `C¹` with compact support in `B`. The function
`χ h barD ψ + h ψ barD χ`, in a fixed direction `v`, is integrable on `B ∩ D` and has integral
zero there. -/
theorem integral_cutoff_product (hD : IsOpen D) (hB : IsOpen B)
    (hh : DifferentiableOn ℂ h (B ∩ D))
    (hχ : LipschitzWith K χ) (hs : tsupport χ ⊆ D)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (ht : tsupport ψ ⊆ B)
    (v : E) :
    IntegrableOn (fun x => (χ x : ℂ) * (h x * barD ψ x v) +
      h x * ψ x * barD (fun z => (χ z : ℂ)) x v) (B ∩ D) μ ∧
    (∫ x in B ∩ D, (χ x : ℂ) * (h x * barD ψ x v) +
      h x * ψ x * barD (fun z => (χ z : ℂ)) x v ∂μ) = 0 := by
  obtain ⟨hcompact, L, hLip⟩ := lipschitz_cutoff_product hD hB hh hχ hs
    hψ.locallyLipschitz hc ht
  obtain ⟨hint, hzero⟩ := barD_integral (μ := μ) hLip hcompact v
  have hcastSupp : tsupport (fun x => (χ x : ℂ)) ⊆ tsupport χ :=
    tsupport_comp_subset (show ((0 : ℝ) : ℂ) = 0 by simp) χ
  have hprodSupp : tsupport (fun x => (χ x : ℂ) * ψ x * h x) ⊆ B ∩ D := by
    intro x hx
    have hx' := tsupport_mul_subset_left hx
    exact ⟨ht (tsupport_mul_subset_right hx'), hs (hcastSupp (tsupport_mul_subset_left hx'))⟩
  have hvanish : ∀ x, x ∉ B ∩ D → barD (fun z => (χ z : ℂ) * ψ z * h z) x v = 0 := by
    intro x hx
    have hxs : x ∉ tsupport (fun z => (χ z : ℂ) * ψ z * h z) := fun hz => hx (hprodSupp hz)
    apply barD_of_eventually_zero _ v
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hxs] with z hz
    exact image_eq_zero_of_notMem_tsupport (f := fun z => (χ z : ℂ) * ψ z * h z) hz
  have hae : (fun x => barD (fun z => (χ z : ℂ) * ψ z * h z) x v) =ᵐ[μ.restrict (B ∩ D)]
      (fun x => (χ x : ℂ) * (h x * barD ψ x v) +
        h x * ψ x * barD (fun z => (χ z : ℂ)) x v) := by
    filter_upwards [ae_restrict_of_ae (hχ.ae_differentiableAt (μ := μ)),
      ae_restrict_mem (hB.inter hD).measurableSet] with x hχx hx
    exact barD_cutoff_product hχx (hψ.differentiable (by norm_num) x)
      ((hh x hx).differentiableAt ((hB.inter hD).mem_nhds hx)) v
  constructor
  · exact hint.integrableOn.congr_fun_ae hae
  · calc
      (∫ x in B ∩ D, (χ x : ℂ) * (h x * barD ψ x v) +
        h x * ψ x * barD (fun z => (χ z : ℂ)) x v ∂μ) =
          ∫ x in B ∩ D, barD (fun z => (χ z : ℂ) * ψ z * h z) x v ∂μ :=
        integral_congr_ae hae.symm
      _ = ∫ x, barD (fun z => (χ z : ℂ) * ψ z * h z) x v ∂μ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hvanish
      _ = 0 := hzero

end KahlerExtension
