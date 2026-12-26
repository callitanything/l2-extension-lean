module

public import OTConverse.Basic.Properties
public import KahlerExtension.Cutoffs.LocalRemoval

/-!
# Consequences of the weak equation on balls

A weak solution on a ball gives a holomorphic representative. The constant function also
detects the measure of the omitted part. Combining the two conclusions gives local removal
on balls that meet the original domain.
-/

public section
noncomputable section

open Metric Set MeasureTheory Filter Topology KahlerExtension
open scoped ENNReal InnerProductSpace

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {D B G : Set E}

/-- Weak removal on an open set gives holomorphic continuation from its intersection with an
open set. -/
theorem extension_of_weak_removal (hD : IsOpen D) (hB : IsOpen B)
    (hw : ∀ f : E → ℂ, DifferentiableOn ℂ f (B ∩ D) →
      SquareIntegrableUpTo (complexVolume E) D B f →
      WeakCR (complexVolume E) B ((B ∩ D).indicator f))
    {f : E → ℂ} (hf : DifferentiableOn ℂ f (B ∩ D))
    (hi : SquareIntegrableUpTo (complexVolume E) D B f) :
    ∃ F : E → ℂ, DifferentiableOn ℂ F B ∧ EqOn F f (B ∩ D) ∧
      (B ∩ D).indicator f =ᵐ[(complexVolume E).restrict B] F := by
  obtain ⟨F, hF, hAe⟩ := (hw f hf hi).holomorphic_representative hB
  refine ⟨F, hF, ?_, hAe⟩
  have hrest : (B ∩ D).indicator f =ᵐ[(complexVolume E).restrict (B ∩ D)] F :=
    ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hAe
  have hrest' : f =ᵐ[(complexVolume E).restrict (B ∩ D)] F := by
    filter_upwards [hrest, ae_restrict_mem (hB.inter hD).measurableSet] with x hx hmem
    simpa [hmem] using hx
  exact (Measure.eqOn_open_of_ae_eq hrest' (hB.inter hD) hf.continuousOn
    (hF.mono inter_subset_left).continuousOn).symm

/-- Weak removal on a reached convex open set makes its omitted part null. -/
theorem null_of_weak_removal (hD : IsOpen D) (hB : IsOpen B) (hc : Convex ℝ B)
    (hne : (B ∩ D).Nonempty)
    (hw : ∀ f : E → ℂ, DifferentiableOn ℂ f (B ∩ D) →
      SquareIntegrableUpTo (complexVolume E) D B f →
      WeakCR (complexVolume E) B ((B ∩ D).indicator f)) :
    complexVolume E (B \ D) = 0 := by
  have hconst : SquareIntegrableUpTo (complexVolume E) D B (fun _ => (1 : ℂ)) := by
    intro K hK hKB
    simp only [norm_one, one_pow, ENNReal.ofReal_one, lintegral_const, one_mul, Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono inter_subset_left) hK.measure_lt_top
  obtain ⟨F, hF, hEq, hAe⟩ := extension_of_weak_removal hD hB hw
    (differentiableOn_const (c := (1 : ℂ))) hconst
  obtain ⟨a, ha⟩ := hne
  have he : F =ᶠ[𝓝 a] (fun _ => (1 : ℂ)) :=
    Filter.Eventually.mono ((hB.inter hD).mem_nhds ha) hEq
  have hFB : EqOn F (fun _ => (1 : ℂ)) B :=
    eqOn_of_eventuallyEq_convex hB hc ha.1 hF (differentiableOn_const (1 : ℂ)) he
  have hnull : ∀ᵐ x ∂(complexVolume E).restrict B, x ∈ D := by
    filter_upwards [hAe, ae_restrict_mem hB.measurableSet] with x hx hxB
    by_contra hxD
    simp [hxB, hxD, hFB hxB] at hx
  have hh := (ae_restrict_iff' hB.measurableSet).mp hnull
  rw [ae_iff] at hh
  convert hh using 1
  congr 1
  ext x
  simp

/-- Nullity and holomorphic continuation on every reached ball imply local square-integrable
removal near the reached part of the ambient set. -/
theorem local_removal_of_ball_weak (hD : IsOpen D) (hG : IsOpen G)
    (hw : ∀ (x : E) (r : ℝ), ball x r ⊆ G → (ball x r ∩ D).Nonempty →
      ∀ f : E → ℂ, DifferentiableOn ℂ f (ball x r ∩ D) →
        SquareIntegrableUpTo (complexVolume E) D (ball x r) f →
        WeakCR (complexVolume E) (ball x r) ((ball x r ∩ D).indicator f)) :
    HasLocalL2Removal (complexVolume E) D G := by
  intro x hx V hV
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hV (hG.mem_nhds hx.1))
  have hrV : ball x r ⊆ V := fun y hy => (hrsub hy).1
  have hrG : ball x r ⊆ G := fun y hy => (hrsub hy).2
  have hne : (ball x r ∩ D).Nonempty := by
    obtain ⟨y, hyD, hyr⟩ := mem_closure_iff_nhds.mp hx.2 (ball x r)
      (isOpen_ball.mem_nhds (mem_ball_self hr))
    exact ⟨y, hyD, hyr⟩
  refine ⟨ball x r, isOpen_ball, mem_ball_self hr, hrV,
    null_of_weak_removal hD isOpen_ball (convex_ball x r) hne (hw x r hrG hne), ?_⟩
  intro f hf hi
  have hi' : SquareIntegrableUpTo (complexVolume E) D (ball x r) f := by
    intro K hK hKsub
    exact lt_of_le_of_lt (lintegral_mono_set (inter_subset_inter_left D hKsub)) hi
  obtain ⟨F, hF, hEq, _⟩ := extension_of_weak_removal hD isOpen_ball (hw x r hrG hne) hf hi'
  exact ⟨F, hF, hEq⟩

end OTConverse
