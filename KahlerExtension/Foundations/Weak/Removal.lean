module

public import KahlerExtension.Foundations.Weak.Equation
public import KahlerExtension.Foundations.Weak.Identity

/-!
# Removal via a holomorphic representative

For Lemma 3.1(b) of the manuscript, first apply the weak equation to data on
the intersection. Applying it also to the constant one proves nullity on
a convex open set that meets the domain. Both theorems assume local
regularity: every weak solution of the Cauchy–Riemann equation on the open
set agrees almost everywhere with a holomorphic function.
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {D B : Set E} {h : E → ℂ}

/-- Let the open sets `D` and `B` have cutoffs in the sense of `HasSmallCutoffs`, and assume that
every weak solution of the Cauchy–Riemann equation on `B` agrees almost everywhere with a
holomorphic function. If `h` is holomorphic on `B ∩ D` and square integrable on `K ∩ D` for every
compact `K ⊆ B`, then there is a holomorphic function on `B` that equals `h` on `B ∩ D` and agrees
almost everywhere on `B` with the extension of `h` by zero. -/
theorem HasSmallCutoffs.extension_of_regularity (hcut : HasSmallCutoffs μ D B)
    (hD : IsOpen D) (hB : IsOpen B)
    (hreg : ∀ u : E → ℂ, WeakCR μ B u →
      ∃ F : E → ℂ, DifferentiableOn ℂ F B ∧ u =ᵐ[μ.restrict B] F)
    (hh : DifferentiableOn ℂ h (B ∩ D)) (h2 : SquareIntegrableUpTo μ D B h) :
    ∃ F : E → ℂ, DifferentiableOn ℂ F B ∧ EqOn F h (B ∩ D) ∧
      (B ∩ D).indicator h =ᵐ[μ.restrict B] F := by
  obtain ⟨F, hF, hAe⟩ := hreg _ (hcut.weakCR hD hB hh h2)
  refine ⟨F, hF, ?_, hAe⟩
  have hrest : (B ∩ D).indicator h =ᵐ[μ.restrict (B ∩ D)] F :=
    ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hAe
  have hrest' : h =ᵐ[μ.restrict (B ∩ D)] F := by
    filter_upwards [hrest, ae_restrict_mem (hB.inter hD).measurableSet] with x hx hmem
    simpa [hmem] using hx
  exact (Measure.eqOn_open_of_ae_eq hrest' (hB.inter hD) hh.continuousOn
    (hF.mono inter_subset_left).continuousOn).symm

/-- Let the open sets `D` and `B` have cutoffs in the sense of `HasSmallCutoffs`, with `B` convex
and `B ∩ D` nonempty, and assume that every weak solution of the Cauchy–Riemann equation on `B`
agrees almost everywhere with a holomorphic function. Then `B \ D` has measure zero. -/
theorem HasSmallCutoffs.null_of_regularity (hcut : HasSmallCutoffs μ D B)
    (hD : IsOpen D) (hB : IsOpen B) (hc : Convex ℝ B) (hne : (B ∩ D).Nonempty)
    (hreg : ∀ u : E → ℂ, WeakCR μ B u →
      ∃ F : E → ℂ, DifferentiableOn ℂ F B ∧ u =ᵐ[μ.restrict B] F) :
    μ (B \ D) = 0 := by
  have hconst : SquareIntegrableUpTo μ D B (fun _ => (1 : ℂ)) := by
    intro K hK hKB
    simp only [norm_one, one_pow, ENNReal.ofReal_one, lintegral_const, one_mul, Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono inter_subset_left) hK.measure_lt_top
  obtain ⟨F, hF, hEq, hAe⟩ := hcut.extension_of_regularity hD hB hreg
    (differentiableOn_const (c := (1 : ℂ))) hconst
  obtain ⟨a, ha⟩ := hne
  have he : F =ᶠ[𝓝 a] (fun _ => (1 : ℂ)) :=
    Filter.Eventually.mono ((hB.inter hD).mem_nhds ha) hEq
  have hFB : EqOn F (fun _ => (1 : ℂ)) B :=
    eqOn_of_eventuallyEq_convex hB hc ha.1 hF (differentiableOn_const (1 : ℂ)) he
  have hnull : ∀ᵐ x ∂μ.restrict B, x ∈ D := by
    filter_upwards [hAe, ae_restrict_mem hB.measurableSet] with x hx hxB
    by_contra hxD
    simp [hxB, hxD, hFB hxB] at hx
  have := (ae_restrict_iff' hB.measurableSet).mp hnull
  rw [ae_iff] at this
  convert this using 1
  congr 1
  ext x
  simp

end KahlerExtension
