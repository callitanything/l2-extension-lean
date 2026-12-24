module

public import KahlerExtension.Foundations.Averages.KernelFamily
public import KahlerExtension.Foundations.Averages.WeakSlide

/-!
# Levi sign for a fixed smooth average

The real continuous function in Lemma 2.2 need not be bounded
at infinity. Its nonnegativity permits the weak Levi test.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {u k : E → ℝ}

/-- For a nonnegative continuous plurisubharmonic function on the whole space, the convolution
with an averaging kernel supported in the unit ball has nonnegative Levi form at the origin. -/
theorem slide_levi_nonneg_of_global (hu : Continuous u)
    (hpsh : IsPSHOn (fun z => (u z : EReal)) univ)
    (h0 : ∀ z, 0 ≤ u z) (hk : IsAverageKernel (complexVolume E) 1 k) (v : E) :
    0 ≤ leviValue (slide (complexVolume E) u k) 0 v := by
  obtain ⟨_, hks, hkc, hs, hp, _, _⟩ := hk
  exact (weak_levi_of_nonnegative isOpen_univ hpsh (fun z _ => h0 z)).slide_nonneg
    hu.locallyIntegrable hks hkc hs hp (subset_univ _) v

end KahlerExtension
