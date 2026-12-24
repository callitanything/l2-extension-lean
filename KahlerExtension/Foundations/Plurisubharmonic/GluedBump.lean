module

public import KahlerExtension.Foundations.Plurisubharmonic.Local
public import KahlerExtension.Foundations.Plurisubharmonic.TruncateWeight
public import KahlerExtension.Foundations.Plurisubharmonic.LeviPSH
public import KahlerExtension.Foundations.Levi.LeviNorm
public import KahlerExtension.Foundations.Levi.LeviRules
public import KahlerExtension.Foundations.MongeAmpere.SmoothCapacity

/-!
# Global extension of a test by a quadratic barrier

A bounded test in the detection argument for Lemma 2.2
can be continued to the entire space by taking a maximum
on an overlap. The extension may be positive outside the
prescribed ball.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {u : E → ℝ} {p : E} {R M : ℝ}

/-- Let `u` be a smooth test with values in `[0, 1]` and nonnegative Levi form on
`closedBall p (2 R)`, and let `u ≤ M` there with `M ≥ 1/8`. There is a real-valued
plurisubharmonic function `g` on the whole space with `u - M ≤ g ≤ 0` on `closedBall p R` and
`g ≤ -1/8` at the points of that ball where `u = 0`. -/
theorem global_dip (hR : 0 < R) (hu : IsUnitLeviTest (closedBall p (2 * R)) u)
    (hM : 1 / 8 ≤ M) (hb : ∀ z ∈ closedBall p (2 * R), u z ≤ M) :
    ∃ g : E → ℝ, IsPSHOn (fun z => (g z : EReal)) univ ∧
      ∀ z ∈ closedBall p R, u z - M ≤ g z ∧ g z ≤ 0 ∧
        (u z = 0 → g z ≤ -(1 / 8)) := by
  classical
  let F : E → ℝ := fun z => (1 / (2 * R ^ 2)) * ‖z - p‖ ^ 2 - 1
  let h : E → ℝ := fun z => u z - M
  let g : E → ℝ := fun z => if z ∈ ball p (2 * R) then max (h z) (F z) else F z
  have hc : 0 < 1 / (2 * R ^ 2) := by positivity
  have hnorm : ContDiff ℝ 2 (fun z : E => ‖z - p‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℂ
  have hFs : ContDiff ℝ 2 F := (contDiff_const.mul hnorm).sub contDiff_const
  have hFlev (z v : E) : 0 ≤ leviValue F z v := by
    dsimp [F]
    have hsub := leviValue_add (p := z) (u := fun z : E => (1 / (2 * R ^ 2)) * ‖z - p‖ ^ 2) ((contDiff_const.mul hnorm).contDiffAt)
      ((contDiff_const.neg : ContDiff ℝ 2 (fun _ : E => -(1 : ℝ))).contDiffAt) v
    have hneg : leviValue (fun _ : E => -(1 : ℝ)) z v = 0 := by simp [leviValue, secondReal]
    have hmul := leviValue_const_mul (p := z) (1 / (2 * R ^ 2)) hnorm.contDiffAt v
    change 0 ≤ leviValue (fun z : E => (1 / (2 * R ^ 2)) * ‖z-p‖ ^ 2 + -(1 : ℝ)) z v
    rw [hsub, hneg, add_zero, hmul, leviValue_norm_sub_sq]
    positivity
  have hFpsh : IsPSHOn (fun z => (F z : EReal)) univ := isPSHOn_of_levi hFs (fun z _ v => hFlev z v)
  have hhpsh : IsPSHOn (fun z => (h z : EReal)) (ball p (2 * R)) := by
    apply isPSHOn_of_levi ((hu.1.of_le (by simp)).sub contDiff_const)
    intro z hz v
    have hz' : z ∈ closedBall p (2 * R) := ball_subset_closedBall hz
    have hs : leviValue h z v = leviValue u z v := by
      dsimp [h]
      have hh := leviValue_add (p := z) ((hu.1.of_le (by simp) : ContDiff ℝ 2 u).contDiffAt)
        ((contDiff_const.neg : ContDiff ℝ 2 (fun _ : E => -M)).contDiffAt) v
      have hz0 : leviValue (fun _ : E => -M) z v = 0 := by simp [leviValue, secondReal]
      simpa only [sub_eq_add_neg, hz0, add_zero] using hh
    rw [hs]
    exact (hu.2 z hz').2 v
  have houter (z : E) (hz : z ∈ (closedBall p (3 * R / 2))ᶜ) : 0 ≤ F z := by
    have hzdist : 3 * R / 2 < ‖z - p‖ := by simpa [mem_closedBall, dist_eq_norm, not_le] using hz
    dsimp [F]
    have hsq : (3 * R / 2) ^ 2 < ‖z - p‖ ^ 2 := by nlinarith [norm_nonneg (z-p)]
    have hden : 0 < 2 * R ^ 2 := by positivity
    rw [div_mul_eq_mul_div, one_mul, sub_nonneg, le_div_iff₀ hden]
    nlinarith
  have hgin (z : E) (hz : z ∈ ball p (2 * R)) : g z = max (h z) (F z) := by
    change (if z ∈ ball p (2 * R) then max (h z) (F z) else F z) = _
    split <;> simp_all
  have hgout (z : E) (hz : z ∈ (closedBall p (3 * R / 2))ᶜ) : g z = F z := by
    by_cases hz' : z ∈ ball p (2 * R)
    · rw [hgin z hz', max_eq_right]
      have hh := hb z (ball_subset_closedBall hz')
      dsimp [h]
      linarith [houter z hz]
    · change (if z ∈ ball p (2 * R) then max (h z) (F z) else F z) = _
      split <;> simp_all
  have hgpsh : IsPSHOn (fun z => (g z : EReal)) univ := by
    apply IsPSHOn.of_local isOpen_univ
    intro z _
    by_cases hz : z ∈ ball p (2 * R)
    · refine ⟨ball p (2 * R), isOpen_ball, hz, ?_⟩
      apply (hhpsh.sup (hFpsh.mono (subset_univ _))).congr
      intro y hy
      change max (h y : EReal) (F y : EReal) = (g y : EReal)
      rw [hgin y hy]
      by_cases hh : h y ≤ F y
      · simp [max_eq_right hh, EReal.coe_le_coe_iff.mpr hh]
      · have hh' : F y ≤ h y := le_of_not_ge hh
        simp [max_eq_left hh', EReal.coe_le_coe_iff.mpr hh']
    · have hzout : z ∈ (closedBall p (3 * R / 2))ᶜ := by
        change ¬ dist z p ≤ 3 * R / 2
        have hzdist : 2 * R ≤ dist z p := le_of_not_gt hz
        linarith
      refine ⟨(closedBall p (3 * R / 2))ᶜ, isClosed_closedBall.isOpen_compl, hzout, ?_⟩
      apply (hFpsh.mono (subset_univ _)).congr
      intro y hy
      change (F y : EReal) = (g y : EReal)
      rw [hgout y hy]
  refine ⟨g, hgpsh, ?_⟩
  intro z hz
  have hzin : z ∈ ball p (2 * R) := (closedBall_subset_ball (by linarith : R < 2 * R)) hz
  have hFneg : F z ≤ -(1 / 2) := by
    have hdist : ‖z - p‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hsq : ‖z-p‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (z-p)]
    have hden : 0 < 2 * R ^ 2 := by positivity
    dsimp [F]
    rw [div_mul_eq_mul_div, one_mul]
    have hh : ‖z-p‖ ^ 2 / (2 * R ^ 2) ≤ 1 / 2 := by
      apply (div_le_iff₀ hden).2
      nlinarith
    linarith
  rw [hgin z hzin]
  refine ⟨le_max_left _ _, max_le ?_ (by linarith), ?_⟩
  · dsimp [h]; linarith [hb z (ball_subset_closedBall hzin)]
  · intro hu0
    apply max_le
    · dsimp [h]; linarith
    · linarith

end KahlerExtension
