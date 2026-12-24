module

public import KahlerExtension.Cutoffs.DirichletIntegral.DualDirection

/-!
# From an open family to all real directions

Taking the difference of two nearby first components recovers any
sufficiently small vector. Real scalar multiplication then yields
each direction needed in Lemma 6.3.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E} {u : E → ℝ} {v : E}

/-- If u has the estimate `HasDualBound` on `D` in the direction of the first component of every
pair in a nonempty open set of pairs, then it has the estimate in every direction. -/
theorem hasDualBound_of_open_pairs {W : Set (E × E)}
    (hW : IsOpen W) (hne : W.Nonempty) (h : ∀ x ∈ W, HasDualBound D u x.1) :
    ∀ v : E, HasDualBound D u v := by
  intro v
  obtain ⟨x, hx⟩ := hne
  have hcont : Continuous (fun t : ℝ => (x.1 + t • v, x.2)) := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, (x.1 + t • v, x.2) ∈ W := by
    have ht : Tendsto (fun t : ℝ => (x.1 + t • v, x.2)) (𝓝[>] 0) (𝓝 x) := by
      simpa using (hcont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
    exact ht.eventually (hW.mem_nhds hx)
  obtain ⟨t, ht, htW⟩ := (eventually_mem_nhdsWithin.and he).exists
  have hne : t ≠ 0 := ne_of_gt ht
  have hr : HasDualBound D u (x.1 + t • v) := h _ htW
  have hh := hr.add ((h x hx).smul (-1))
  have hc : HasDualBound D u (t • v) := by
    simpa [add_right_comm, add_assoc] using hh
  simpa [inv_smul_smul₀ hne] using hc.smul t⁻¹

end KahlerExtension
