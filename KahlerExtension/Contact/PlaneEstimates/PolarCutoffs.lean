module

public import KahlerExtension.Foundations.Plane.Cubic
public import KahlerExtension.Foundations.Levi.LeviChain
public import KahlerExtension.Contact.PlaneEstimates.Tests

/-!
# Closedness cutoffs from normalized poles

The second sequence in Lemma 6.1 needs no bound on the order of
the poles. A smooth sequence tending to zero off the holes and
less than minus one on the relevant defect suffices.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D N S K : Set E} {q : E → ℝ}

/-- The normalized smooth pole condition from Lemma 6.1. Small values
are needed only on the part of the missing set in K. -/
def HasPlanePoles (D S K : Set E) : Prop :=
  ∃ v : ℕ → E → ℝ,
    (∀ j, ContDiff ℝ 2 (v j) ∧
      (∀ z ∈ S, v j z ≤ 0 ∧ ∀ w, 0 ≤ leviValue (v j) z w) ∧
      (∀ z ∈ K, z ∉ D → v j z < -1)) ∧
    (∀ᵐ z ∂(complexVolume E).restrict (S ∩ D),
      Tendsto (fun j => v j z) atTop (𝓝 0))

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- At a point where q is C², the Levi form of max(q, 0)³ is at least 3 max(q, 0)² times the Levi
form of q. -/
theorem leviValue_positiveCube {z : E} (hq : ContDiffAt ℝ 2 q z) (w : E) :
    3 * max (q z) 0 ^ 2 * leviValue q z w ≤ leviValue (positiveCube ∘ q) z w := by
  rw [leviValue_comp hq positiveCube_contDiff.contDiffAt,
    (positiveCube_deriv (q z)).deriv, (positiveCube_second (q z)).deriv]
  have hp : 0 ≤ max (q z) 0 := le_max_right _ _
  have hs : 0 ≤ (fderiv ℝ q z w) ^ 2 + (fderiv ℝ q z (Complex.I • w)) ^ 2 := by positivity
  nlinarith

/-- Normalized poles for `D` on sets `S` and `K` that both contain `N` give the cutoffs for
closedness on `N`. -/
theorem HasPlanePoles.cutoffs (h : HasPlanePoles D S K) (hn : N ⊆ S)
    (hk : N ⊆ K) : HasPlaneCutoffs D N := by
  obtain ⟨v, hv, hlim⟩ := h
  let q : ℕ → E → ℝ := fun j z => 1 + v j z
  refine ⟨fun j => positiveCube ∘ q j, ?_, ?_⟩
  · intro j
    have hq : ContDiff ℝ 2 (q j) := contDiff_const.add (hv j).1
    refine ⟨positiveCube_contDiff.comp hq, ?_, ?_⟩
    · intro z hz
      by_contra hzd
      have hneg : v j z < -1 := (hv j).2.2 z (hk hz.1) hzd
      have hev : ∀ᶠ x in 𝓝 z, v j x < -1 :=
        (hv j).1.continuous.continuousAt.eventually (eventually_lt_nhds hneg)
      have hzero : (positiveCube ∘ q j) =ᶠ[𝓝 z] 0 := by
        filter_upwards [hev] with x hx
        change positiveCube (1 + v j x) = 0
        simp [positiveCube, max_eq_right (show 1 + v j x ≤ 0 by linarith)]
      exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) hz.2
    · intro z hz
      have hv0 := (hv j).2.1 z (hn hz)
      have hnon : 0 ≤ max (q j z) 0 := le_max_right _ _
      have hle : max (q j z) 0 ≤ 1 := by
        dsimp [q]
        exact max_le (by linarith [hv0.1]) (by norm_num)
      refine ⟨?_, ?_⟩
      · change max (q j z) 0 ^ 3 ∈ Icc (0 : ℝ) 1
        exact ⟨by positivity, pow_le_one₀ hnon hle⟩
      · intro w
        have hbase : 0 ≤ leviValue (q j) z w := by
          dsimp [q]
          rw [leviValue_add contDiffAt_const (hv j).1.contDiffAt, leviValue_const]
          simpa using hv0.2 w
        have hcomp := leviValue_positiveCube (z := z) hq.contDiffAt w
        have hp : 0 ≤ 3 * max (q j z) 0 ^ 2 * leviValue (q j) z w := by positivity
        linarith
  · have hlim' : ∀ᵐ z ∂(complexVolume E).restrict (N ∩ D),
        Tendsto (fun j => v j z) atTop (𝓝 0) :=
      ae_mono (Measure.restrict_mono (inter_subset_inter_left D hn) le_rfl) hlim
    filter_upwards [hlim'] with z hz
    have hq : Tendsto (fun j => q j z) atTop (𝓝 1) := by
      dsimp [q]
      simpa using tendsto_const_nhds.add hz
    have hc : Tendsto positiveCube (𝓝 1) (𝓝 1) := by
      simpa [positiveCube] using (positiveCube_contDiff.continuous.continuousAt (x := 1)).tendsto
    exact hc.comp hq

end KahlerExtension
