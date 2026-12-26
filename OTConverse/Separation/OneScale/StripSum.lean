module

public import OTConverse.Separation.OneScale.SmoothStrip
public import OTConverse.Separation.OneScale.BarrierRegion

/-!
# Sums of smooth plurisubharmonic strips

Each strip function is positive on its barrier and vanishes off the strip. A finite sum
gives one function that is positive along the entire boundary of the region to be patched.
-/

public section

noncomputable section

open Set Finset
open scoped BigOperators Classical ContDiff
open KahlerExtension

namespace OTConverse

/-- The Levi form of a finite sum of smooth functions is the sum of the Levi forms. -/
theorem leviValue_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (x v : E) :
    leviValue (fun z => ∑ i ∈ s, f i z) x v = ∑ i ∈ s, leviValue (f i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [leviValue_const]
  | @insert i s hi ih =>
    have hiS : ContDiff ℝ 2 (f i) := hf i (by simp)
    have hsS : ∀ j ∈ s, ContDiff ℝ 2 (f j) := fun j hj => hf j (by simp [hj])
    have hsum : ContDiff ℝ 2 (fun z => ∑ j ∈ s, f j z) := ContDiff.sum hsS
    simp only [Finset.sum_insert hi]
    rw [leviValue_add hiS.contDiffAt hsum.contDiffAt, ih hsS]

/-- For every strip width, a nonnegative smooth function with nonnegative Levi form
is positive on each barrier axis and vanishes away from all strips. -/
theorem exists_barrier_strip_sum (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : EuclideanSpace ℂ (Fin n) → ℝ, ContDiff ℝ ∞ s ∧
      (∀ z, 0 ≤ s z) ∧ (∀ z v, 0 ≤ leviValue s z v) ∧
      (∀ z, (∃ i : Fin n × Fin 4,
        |(barrierSigma (barrierCoeff n) (barrierAlpha n) i z).re| < δ) → 0 < s z) ∧
      (∀ z, (∀ i : Fin n × Fin 4,
        δ ≤ |(barrierSigma (barrierCoeff n) (barrierAlpha n) i z).re|) → s z = 0) := by
  let ι := Fin n × Fin 4
  have hex (i : ι) := exists_smooth_psh_strip
    (barrierSigma_differentiable (barrierCoeff n) (barrierAlpha n) i)
    (barrierSigma_smooth (barrierCoeff n) (barrierAlpha n) i) hδ
  let f : ι → EuclideanSpace ℂ (Fin n) → ℝ := fun i => Classical.choose (hex i)
  have hf (i : ι) := Classical.choose_spec (hex i)
  let s : EuclideanSpace ℂ (Fin n) → ℝ := fun z => ∑ i : ι, f i z
  have hsmooth : ContDiff ℝ ∞ s := ContDiff.sum (fun i _ => (hf i).1)
  have hnonneg (z : EuclideanSpace ℂ (Fin n)) : 0 ≤ s z := by
    exact Finset.sum_nonneg (fun i _ => (hf i).2.2.1 z)
  have hlev (z v : EuclideanSpace ℂ (Fin n)) : 0 ≤ leviValue s z v := by
    rw [leviValue_finset_sum _ _ (fun i _ => ((hf i).1.of_le (by simp))) z v]
    exact Finset.sum_nonneg (fun i _ => (hf i).2.2.2.2.2 z v)
  refine ⟨s, hsmooth, hnonneg, hlev, ?_, ?_⟩
  · intro z ⟨i, hi⟩
    have hipos : 0 < f i z := (hf i).2.2.2.1 z hi
    have hi_le : f i z ≤ s z := Finset.single_le_sum (fun j _ => (hf j).2.2.1 z) (Finset.mem_univ i)
    linarith
  · intro z hz
    apply Finset.sum_eq_zero
    intro i _
    exact (hf i).2.2.2.2.1 z (hz i)

end OTConverse
