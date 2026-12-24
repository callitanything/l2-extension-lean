module

public import KahlerExtension.Cutoffs.DirichletIntegral.DirectionalBound

/-!
# Vanishing of directional pairings

Let the test vary with the smooth cutoff in Lemma 3.4(b).
The fixed additive constant in the directional bound can be
removed by rescaling before passing to the limit.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {N : Set E} {u : E → ℝ} {v : E} {C : ℝ}

/-- Assume a directional bound for u on N in the direction v. If fₙ are C¹ functions with compact
support in N whose square integrals tend to zero, then the pairings of u with ∂ᵥ fₙ tend to zero. -/
theorem DirectionalBound.tendsto_zero (h : DirectionalBound N u v C)
    {f : ℕ → E → ℝ} (hf : ∀ n, ContDiff ℝ 1 (f n) ∧ HasCompactSupport (f n) ∧
      tsupport (f n) ⊆ N)
    (ht : Tendsto (fun n => ∫ z, f n z ^ 2 ∂complexVolume E) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, u z * fderiv ℝ (f n) z v ∂complexVolume E)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : Tendsto (fun t : ℝ => C * t⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C
  obtain ⟨t, ht0, htε⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hc.eventually (gt_mem_nhds hε))).exists
  have he : Tendsto (fun n => C * (t⁻¹ + t * ∫ z, f n z ^ 2 ∂complexVolume E))
      atTop (𝓝 (C * t⁻¹)) := by
    simpa using ((ht.const_mul t).const_add t⁻¹).const_mul C
  filter_upwards [he.eventually (gt_mem_nhds htε)] with n hn
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (h.scaled (hf n).1 (hf n).2.1 (hf n).2.2 ht0) hn

end KahlerExtension
