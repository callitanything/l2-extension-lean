module

public import KahlerExtension.OhsawaTakegoshi.RegularCase
public import KahlerExtension.Foundations.Pseudoconvex.SublevelPC

/-!
# Restriction to regular domains

The unrestricted hyperplane estimate of Lemma 2.3 supplies
all the regular cases in the reduction.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

universe u

variable {C : ℝ≥0} {d : ℝ}

/-- The general hyperplane estimate at diameter at most d contains the regular case with the same
constant. -/
theorem HasHyperplaneExtension.regular_case (h : HasHyperplaneExtension.{u} d C) :
    HasRegularHyperplaneExtension.{u} d C := by
  intro E S _ _ _ _ _ _ _ _ _ _ hdim D hD hdiam a L u hu hlev W hW hDW f hf hfin
  have hpsh : IsPSHOn (fun z => (u z : EReal)) D := by
    apply isPSHOn_of_levi (hu.of_le (by norm_num))
    intro z hz v
    by_cases hv : v = 0
    · subst v
      simp [leviValue, secondReal]
    · exact (hlev z (subset_closure hz) v hv).le
  have hfD : DifferentiableOn ℂ f (sectionMap a L ⁻¹' D) :=
    hf.mono (fun z hz => hDW (subset_closure hz))
  simpa only [Function.comp_def] using
    (h hdim D hD.isPseudoconvex hD.isBounded hdiam a L (fun z => (u z : EReal)) hpsh f hfD hfin)

end KahlerExtension
