module

public import KahlerExtension.Foundations.Weak.Equation

/-!
# Locality of the weak equation

In Lemma 3.1(b) of the manuscript the zero extension need be locally
integrable only on the ball under consideration. A truncation outside a
compact subset of that ball preserves the weak equation on the interior.
-/

public section

open MeasureTheory Set Filter Topology Metric

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {B : Set E} {u : E → ℂ}

/-- Let `u` satisfy the weak Cauchy–Riemann equation on `B`, and let `K ⊆ B` be compact. The
function equal to `u` on `K` and zero elsewhere is locally integrable on the whole space and
satisfies the weak equation on every subset `U` of `K`. -/
theorem WeakCR.truncate (hw : WeakCR μ B u) {K : Set E}
    (hc : IsCompact K) (hs : K ⊆ B) {U : Set E} (hU : U ⊆ K) :
    LocallyIntegrable (K.indicator u) μ ∧ WeakCR μ U (K.indicator u) := by
  have hi : Integrable (K.indicator u) μ := by
    rw [integrable_indicator_iff hc.measurableSet]
    exact hw.1.integrableOn_compact_subset hs hc
  refine ⟨hi.locallyIntegrable, hi.locallyIntegrable.locallyIntegrableOn U, ?_⟩
  intro ψ hψ hψc hψs v
  have heq : (fun x => K.indicator u x * barD ψ x v) =
      (fun x => u x * barD ψ x v) := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · have hxt : x ∉ tsupport ψ := fun h => hx (hU (hψs h))
      have hz : ψ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hxt] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      rw [barD_of_eventually_zero hz]
      simp
  rw [heq]
  exact hw.2 ψ hψ hψc (hψs.trans (hU.trans hs)) v

end KahlerExtension
