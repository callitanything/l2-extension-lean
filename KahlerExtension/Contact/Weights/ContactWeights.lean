module

public import KahlerExtension.Contact.Weights.ExtendTests
public import KahlerExtension.Cutoffs.DirichletIntegral.EnergyBall
public import KahlerExtension.Contact.PlaneEstimates.Polar

/-!
# Common extension at a contact point

Prove the weight assertion of Lemma 6.3 directly from the
plane localization conclusion and locally integrable coefficients.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E} {p : E} {r : ℝ} {N G : Set E} {A : E → E →L[ℂ] E}
  {q : E → ℝ}

/-- The extension of plurisubharmonic functions in Lemma 6.3. Let a contact ball for `G` in the
interior of the closure of `D` be given, where plurisubharmonic functions extend from `D` to `G`.
Suppose that the missing positive part is pluripolar on almost all translates, that the field `A`
is continuous and nonnegative on `D` with smooth cutoffs, and that its coefficients are locally
integrable on a set `N` that contains the center. Then one neighborhood `V` of the center has the
property that every plurisubharmonic function on `D` extends from `V ∩ D` to `V`. -/
theorem IsContactBall.extend_weights (h : IsContactBall (interior (closure D)) G p r q)
    (hD : IsOpen D) (hG : IsOpen G) (hDG : D ⊆ G) (he : ExtendsPSH D G)
    (hpol : HasPolarContactSections D p r q)
    (hA : ContinuousOn A D) (hp : ∀ z ∈ D, ∀ v : E, 0 ≤ formValue (A z) v)
    (hc : HasSmoothCutoffs D A)
    (hm : HasLocalCoefficients (complexVolume E) D N A) (hpN : p ∈ N) :
    ∃ V ∈ 𝓝 p, ∀ φ : E → EReal, IsPSHOn φ D →
      ∃ ψ : E → EReal, IsPSHOn ψ V ∧ EqOn ψ φ (V ∩ D) := by
  have hpD : p ∈ closure D := interior_subset h.1
  obtain ⟨d, hd, _, ht⟩ := h.common_tests hG (h.normalized_poles hD hpol)
  have hd' : ball p d ∈ 𝓝 p := ball_mem_nhds p hd
  obtain ⟨R, hR, hs, hn, χ, hχ⟩ := energy_ball hD hA hp hc hm hpN hpD hd'
  exact ht.extend_weights hD hG hDG he hd' isBounded_ball hpD isOpen_ball
    (mem_ball_self hR) hs hn hχ

end KahlerExtension
