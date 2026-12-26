module

public import OTConverse.Separation.OneScale.CompactLocalization
public import OTConverse.Separation.OneScale.BarrierRegion

/-! # Localization of barrier strips near the sphere -/

public section

noncomputable section

open Set Metric Finset
open scoped Classical

namespace OTConverse

/-- Thin strips in a thin annulus about the unit sphere lie in any prescribed positive
neighborhood of the compact barrier set. -/
theorem barrier_annulus_localization (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ δ ≤ barrierAlpha n / 2 ∧
      ∀ x : EuclideanSpace ℂ (Fin n), |‖x‖ - 1| ≤ δ →
        (∃ i : Fin n × Fin 4,
          |(barrierSigma (barrierCoeff n) (barrierAlpha n) i x).re| ≤ δ) →
        x ∈ thickening (ε / 2) (barrierSet (barrierCoeff n) (barrierAlpha n)) := by
  let E := EuclideanSpace ℂ (Fin n)
  let ι := Fin n × Fin 4
  let K : Set E := closedBall 0 2
  let U : Set E := thickening (ε / 2) (barrierSet (barrierCoeff n) (barrierAlpha n))
  have hK : IsCompact K := isCompact_closedBall _ _
  have hU : IsOpen U := isOpen_thickening
  have hex (i : ι) : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K,
      |‖x‖ - 1| ≤ η → |(barrierSigma (barrierCoeff n) (barrierAlpha n) i x).re| ≤ η → x ∈ U := by
    apply compact_two_equations hK hU (continuous_norm.sub continuous_const)
      (Complex.continuous_re.comp (barrierSigma_smooth (barrierCoeff n) (barrierAlpha n) i).continuous)
    intro x _ hx hi
    change ‖x‖ - 1 = 0 at hx
    change (barrierSigma (barrierCoeff n) (barrierAlpha n) i x).re = 0 at hi
    have hxnorm : ‖x‖ = 1 := by linarith
    have hxX : x ∈ barrierSet (barrierCoeff n) (barrierAlpha n) := by
      constructor
      · simpa [mem_sphere, dist_zero_right] using hxnorm
      · exact ⟨i, hi⟩
    exact self_subset_thickening (by linarith : 0 < ε / 2) _ hxX
  let η : ι → ℝ := fun i => Classical.choose (hex i)
  have hη (i : ι) := Classical.choose_spec (hex i)
  let η' : Option ι → ℝ := fun i => i.elim 1 η
  let m : ℝ := univ.inf' (Finset.univ_nonempty : (univ : Finset (Option ι)).Nonempty) η'
  have hm : 0 < m := by
    apply (Finset.lt_inf'_iff _).2
    intro i _
    cases i with
    | none => simp [η']
    | some i => exact (hη i).1
  have hmle (i : ι) : m ≤ η i := by
    exact Finset.inf'_le η' (Finset.mem_univ (some i))
  let δ : ℝ := min m (min (1 / 4) (barrierAlpha n / 2))
  have ha := (barrierAlpha_bounds n).1
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδm : δ ≤ m := min_le_left _ _
  have hδq : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδa : δ ≤ barrierAlpha n / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, hδq, hδa, ?_⟩
  intro x hx ⟨i, hi⟩
  have hxK : x ∈ K := by
    change dist x 0 ≤ 2
    rw [dist_zero_right]
    have hh := (abs_le.mp hx).2
    linarith
  exact (hη i).2 x hxK (hx.trans (hδm.trans (hmle i))) (hi.trans (hδm.trans (hmle i)))

end OTConverse
