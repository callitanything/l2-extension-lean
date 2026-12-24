module

public import KahlerExtension.Extension.SectionTrace.RadialTrace
public import KahlerExtension.Extension.SectionTrace.TraceProfile

/-!
# A test with signed trace outside the anchor

The inner radius is chosen after an interior point on the section
is fixed in Lemma 7.1. It can be arbitrarily small.
-/

public section

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff InnerProductSpace

namespace KahlerExtension

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {m : ℕ} {r R : ℝ}

/-- For all r > 0 and R > 0 there is a nonnegative C² function on the section, supported in the
closed ball of radius R and bounded below by a positive constant on the ball of radius R / 2,
whose Levi trace in the given orthonormal basis is nonnegative at all points with |z| ≥ r. -/
theorem exists_trace_bump (b : OrthonormalBasis (Fin m) ℂ S) (hr : 0 < r) (hR : 0 < R) :
    ∃ g : S → ℝ, ∃ c : ℝ, 0 < c ∧ ContDiff ℝ 2 g ∧ HasCompactSupport g ∧ tsupport g ⊆ closedBall (0 : S) R ∧
      (∀ z, 0 ≤ g z) ∧ (∀ z ∈ closedBall (0 : S) (R / 2), c ≤ g z) ∧
      ∀ z : S, r ≤ ‖z‖ → 0 ≤ ∑ j, leviValue g z (b j) := by
  let : FiniteDimensional ℂ S := b.toBasis.finiteDimensional_of_finite
  let : ProperSpace S := FiniteDimensional.proper ℂ S
  let a : ℝ := ((m : ℝ) + 1) / r ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  let g : S → ℝ := fun z => traceProfile a R (‖z‖ ^ 2)
  let c : ℝ := (Real.exp (-a * (R / 2) ^ 2) - Real.exp (-a * R ^ 2)) ^ 3
  have hRsq : (R / 2) ^ 2 < R ^ 2 := by nlinarith
  have hc0 : 0 < c := by
    dsimp [c]
    have hh : -a * R ^ 2 < -a * (R / 2) ^ 2 := by nlinarith
    have he := Real.exp_lt_exp.mpr hh
    positivity
  have hg : ContDiff ℝ 2 g :=
    (traceProfile_contDiff a R).comp (contDiff_id.norm_sq ℂ)
  have hsupport : tsupport g ⊆ closedBall (0 : S) R := by
    apply closure_minimal ?_ isClosed_closedBall
    intro z hz
    by_contra hzout
    have hnorm : R < ‖z‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hzout
    have hsq : R ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hmul := mul_le_mul_of_nonneg_left hsq ha.le
    apply hz
    simp [g, traceProfile, positiveCube, hmul]
  have hgc : HasCompactSupport g :=
    (isCompact_closedBall (0 : S) R).of_isClosed_subset (isClosed_tsupport _) hsupport
  refine ⟨g, c, hc0, hg, hgc, hsupport, ?_, ?_, ?_⟩
  · intro z
    simp only [g, traceProfile, positiveCube]
    positivity
  · intro z hz
    have hnorm : ‖z‖ ≤ R / 2 := by simpa [mem_closedBall, dist_zero_right] using hz
    have hsq : ‖z‖ ^ 2 ≤ (R / 2) ^ 2 := by nlinarith [norm_nonneg z]
    have hex : Real.exp (-a * (R / 2) ^ 2) ≤ Real.exp (-a * ‖z‖ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hpos : 0 ≤ Real.exp (-a * (R / 2) ^ 2) - Real.exp (-a * R ^ 2) := by
      have hh : -a * R ^ 2 < -a * (R / 2) ^ 2 := by nlinarith
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr hh.le)
    change (Real.exp (-a * (R / 2) ^ 2) - Real.exp (-a * R ^ 2)) ^ 3 ≤
      max (Real.exp (-a * ‖z‖ ^ 2) - Real.exp (-a * R ^ 2)) 0 ^ 3
    apply pow_le_pow_left₀ hpos
    exact (sub_le_sub_right hex _).trans (le_max_left _ _)
  · intro z hz
    rw [radial_levi_trace b (traceProfile_contDiff a R)]
    apply traceProfile_sign ha.le (sq_nonneg ‖z‖)
    have hsq : r ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hm : (m : ℝ) ≤ a * r ^ 2 := by
      dsimp [a]
      rw [div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hr))]
      linarith
    exact hm.trans (mul_le_mul_of_nonneg_left hsq ha.le)

end KahlerExtension
