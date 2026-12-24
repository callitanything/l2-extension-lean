module

public import KahlerExtension.Foundations.Plurisubharmonic.InfLimit

/-!
# Limits by upper comparison

For the representative in Lemma 3.4(b) the comparison sequences
come from applying one smooth average to another.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

/-- Let `f` be a sequence of extended reals such that for each `m` some sequence `g m` lies above
`f` termwise and converges to `f m`. Then `f` converges to its infimum. -/
theorem tendsto_inf_of_comparison {f : ℕ → EReal} {g : ℕ → ℕ → EReal}
    (hle : ∀ n m, f n ≤ g m n) (hl : ∀ m, Tendsto (g m) atTop (𝓝 (f m))) :
    Tendsto f atTop (𝓝 (⨅ m, f m)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (iInf_le f n)
  intro b hb
  obtain ⟨m, hm⟩ : ∃ m, f m < b := by
    by_contra! h
    exact (not_le.mpr hb) (le_iInf h)
  filter_upwards [(hl m).eventually (Iio_mem_nhds hm)] with n hn
  exact (hle n m).trans_lt hn

end KahlerExtension
