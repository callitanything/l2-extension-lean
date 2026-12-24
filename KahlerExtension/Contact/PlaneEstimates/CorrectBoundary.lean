module

public import KahlerExtension.Contact.PlaneEstimates.SmoothPole

/-!
# Moving a pluripolar boundary set below zero

The contact function is already negative on most of the missing
boundary in Lemma 6.1. A smooth correction keeps the same lower
Levi bound on the closed ball and ensures strict negativity on the
entire missing boundary.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D : Set E} {q : E → ℝ} {p : E} {r c : ℝ} {ψ : E → EReal}

/-- Let q be smooth near a closed ball with Levi form at least c |·|² there, and let ψ be
plurisubharmonic on the whole space and equal to -∞ at the points of the sphere outside the open
set `D` where q ≥ 0. Then there is a sequence of functions, smooth near the closed ball, with the
same lower Levi bound and negative at all points of the sphere outside `D`. At each point of the
open ball where q > 0 and ψ ≠ -∞, some function of the sequence is positive. -/
theorem exists_boundary_corrections (hD : IsOpen D)
    (hq : ∀ z ∈ closedBall p r, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ q y)
    (hl : ∀ z ∈ closedBall p r, ∀ v, c * ‖v‖ ^ 2 ≤ leviValue q z v)
    (hψ : IsPSHOn ψ univ) (hp : ∀ z ∈ {z | z ∈ sphere p r ∧ z ∉ D ∧ 0 ≤ q z}, ψ z = ⊥) :
    ∃ u : ℕ → E → ℝ, (∀ j,
      (∀ z ∈ closedBall p r, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (u j) y) ∧
      (∀ z ∈ closedBall p r, ∀ v, c * ‖v‖ ^ 2 ≤ leviValue (u j) z v) ∧
      (∀ z ∈ sphere p r, z ∉ D → u j z < 0)) ∧
      ∀ z ∈ ball p r, 0 < q z → ψ z ≠ ⊥ → ∃ j, 0 < u j z := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let S := closedBall p r
  let K := {z | z ∈ sphere p r ∧ z ∉ D ∧ 0 ≤ q z}
  have hSc : IsCompact S := isCompact_closedBall _ _
  have hqcont : ContinuousOn q S := by
    intro z hz
    exact (hq z hz).self_of_nhds.continuousAt.continuousWithinAt
  have hqc : ContinuousOn q (sphere p r) := hqcont.mono sphere_subset_closedBall
  have hKclosed : IsClosed K := by
    have hqclosed : IsClosed (sphere p r ∩ q ⁻¹' Ici 0) :=
      hqc.preimage_isClosed_of_isClosed isClosed_sphere isClosed_Ici
    have heq : K = (sphere p r ∩ q ⁻¹' Ici 0) ∩ Dᶜ := by
      ext z
      simp [K, and_assoc, and_left_comm, and_comm]
    rw [heq]
    exact hqclosed.inter hD.isClosed_compl
  have hKsub : K ⊆ S := by
    intro z hz
    exact sphere_subset_closedBall hz.1
  have hKc : IsCompact K := hSc.of_isClosed_subset hKclosed hKsub
  obtain ⟨C, hC⟩ := hSc.exists_bound_of_continuousOn hqcont
  let s := max C 0
  have hs : 0 ≤ s := le_max_right _ _
  have hqbound : ∀ z ∈ S, q z ≤ s := by
    intro z hz
    exact (le_trans (le_abs_self (q z)) (by simpa only [Real.norm_eq_abs] using hC z hz)).trans
      (le_max_left _ _)
  obtain ⟨M, hM⟩ := hψ.smooth_pole hSc hKc hKsub hp
  have hex : ∀ j : ℕ, ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧
      (∀ z ∈ S, w z ≤ 0 ∧ (ψ z ≠ ⊥ → ((ψ z).toReal - M) / ((j : ℝ) + 1) ≤ w z) ∧
        ∀ v, 0 ≤ leviValue w z v) ∧ (∀ z ∈ K, w z < -1) := by
    intro j
    exact hM ((j : ℝ) + 1) (by positivity)
  choose w hw using hex
  let u : ℕ → E → ℝ := fun j z => q z + (s + 1) * w j z
  refine ⟨u, ?_, ?_⟩
  · intro j
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      filter_upwards [hq z hz] with x hx
      exact hx.add (contDiffAt_const.mul (hw j).1.contDiffAt)
    · intro z hz v
      have hqz : ContDiffAt ℝ 2 q z := ((hq z hz).self_of_nhds).of_le (by simp)
      have hwz : ContDiffAt ℝ 2 (w j) z := ((hw j).1.of_le (by simp)).contDiffAt
      have hpw := (hw j).2.1 z hz |>.2.2 v
      have hmul : 0 ≤ (s + 1) * leviValue (w j) z v := by positivity
      change c * ‖v‖ ^ 2 ≤ leviValue (fun z => q z + (s + 1) * w j z) z v
      rw [leviValue_add hqz (contDiffAt_const.mul hwz), leviValue_const_mul (s + 1) hwz]
      linarith [hl z hz v]
    · intro z hz hzd
      have hzS : z ∈ S := sphere_subset_closedBall hz
      have hw0 := (hw j).2.1 z hzS |>.1
      have hmul : (s + 1) * w j z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hw0
      by_cases hqz : 0 ≤ q z
      · have hwneg := (hw j).2.2 z ⟨hz, hzd, hqz⟩
        have hmul' : (s + 1) * w j z < -(s + 1) := by nlinarith
        dsimp [u]
        linarith [hqbound z hzS]
      · dsimp [u]
        linarith
  · intro z hz hqz hψz
    have hzS : z ∈ S := ball_subset_closedBall hz
    have hlim : Tendsto (fun j : ℕ => (s + 1) * (((ψ z).toReal - M) / ((j : ℝ) + 1)))
        atTop (𝓝 0) := by
      have hh : Tendsto (fun j : ℕ => (((j : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
        simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [div_eq_mul_inv, mul_assoc] using hh.const_mul ((s + 1) * ((ψ z).toReal - M))
    have hev : ∀ᶠ j : ℕ in atTop,
        -q z < (s + 1) * (((ψ z).toReal - M) / ((j : ℝ) + 1)) :=
      hlim.eventually (eventually_gt_nhds (by linarith))
    obtain ⟨j, hj⟩ := hev.exists
    refine ⟨j, ?_⟩
    have hwlower := (hw j).2.1 z hzS |>.2.1 hψz
    have hmult := mul_le_mul_of_nonneg_left hwlower (show 0 ≤ s + 1 by linarith)
    dsimp [u]
    linarith

end KahlerExtension
