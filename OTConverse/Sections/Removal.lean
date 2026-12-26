module

public import OTConverse.Basic.Properties
public import KahlerExtension.Cutoffs.LocalRemoval
public import OTConverse.Sections.Removal.AfterWeak
public import OTConverse.Sections.Removal.WeakCR

/-!
# Removal on reached balls

The two local conclusions behind Proposition 3.6 of the converse theorem,
including in dimension zero. The domain in section coordinates need not
be connected. We work on a ball that meets the original open set.
-/

public section

noncomputable section

open Metric Set MeasureTheory Filter Topology KahlerExtension
open scoped ENNReal InnerProductSpace

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {D G : Set E}

/-- On every open ball in the ambient set meeting the original open set,
the omitted part is null for the intrinsic complex volume. -/
theorem LineDefects.null_ball (h : LineDefects D G) (hD : IsOpen D)
    {x : E} {r : ℝ} (hs : ball x r ⊆ G) (hne : (ball x r ∩ D).Nonempty) :
    complexVolume E (ball x r \ D) = 0 := by
  exact null_of_weak_removal hD isOpen_ball (convex_ball x r) hne
    (fun f hf hi => line_defects_weakCR_ball h hD hs hne hf hi)

/-- Line defects have local square-integrable removal in every dimension. -/
theorem LineDefects.localRemoval (h : LineDefects D G) (hD : IsOpen D) (hG : IsOpen G) :
    HasLocalL2Removal (complexVolume E) D G := by
  apply local_removal_of_ball_weak hD hG
  intro x r hs hne f hf hi
  exact line_defects_weakCR_ball h hD hs hne hf hi

end OTConverse
