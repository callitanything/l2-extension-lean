module

public import KahlerExtension.Foundations.Weak.Parts
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Integration of a localized directional derivative

For the test of closedness in Definition 5.1(1), multiplication
by a compactly supported function produces a globally differentiable
coefficient. No regularity outside the open set is needed.
-/

public section

noncomputable section

open Set MeasureTheory Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {D : Set E} {f g : E → ℝ}

/-- Let f be continuously differentiable with compact support in the open set `D`, and let g be
continuously differentiable on `D`. The derivative of f g in a direction `v` is integrable on `D`
with integral zero. Nothing is assumed about g outside `D`. -/
theorem localized_directional_integral (hD : IsOpen D) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (ht : tsupport f ⊆ D) (hg : ContDiffOn ℝ 1 g D) (v : E) :
    IntegrableOn (fun z => fderiv ℝ (fun x => f x * g x) z v) D μ ∧
    (∫ z in D, fderiv ℝ (fun x => f x * g x) z v ∂μ) = 0 := by
  let p : E → ℝ := fun x => f x * g x
  have hp : ContDiff ℝ 1 p := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ D
    · exact hf.contDiffAt.mul (hg.contDiffAt (hD.mem_nhds hx))
    · have hnot : x ∉ tsupport f := fun h => hx (ht h)
      have he : p =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
        simp [p, image_eq_zero_of_notMem_tsupport hy]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq he
  have hpc : HasCompactSupport p := hc.mul_right
  obtain ⟨K, hK⟩ := hp.lipschitzWith_of_hasCompactSupport hpc (by norm_num)
  obtain ⟨hi, hz⟩ := real_directional_integral (μ := μ) hK hpc v
  refine ⟨hi.integrableOn, ?_⟩
  have hs : tsupport (fun z => fderiv ℝ p z v) ⊆ D :=
    (tsupport_fderiv_apply_subset ℝ v).trans ((tsupport_mul_subset_left).trans ht)
  have he : ∀ x ∉ D, fderiv ℝ p x v = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ p z v) (fun h => hx (hs h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero he]
  exact hz

end KahlerExtension
