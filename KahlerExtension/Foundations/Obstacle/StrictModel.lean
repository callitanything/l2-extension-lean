module

public import KahlerExtension.Foundations.Obstacle.StrictBound
public import KahlerExtension.Foundations.Obstacle.JetModel
public import KahlerExtension.Foundations.Plurisubharmonic.LeviPSH

/-!
# The second order model cannot have a positive lower Levi bound

At a free point of Lemma 2.2 a small quadratic perturbation
is below the envelope on a small sphere and above it at the
center. Its Levi sign bounds it by one on the whole ball.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {D : Set E} {c : ℝ} {u : E → ℝ} {L : Set E} {x : E} {κ : ℝ} {l : E →L[ℝ] ℝ}
  {P : E →L[ℝ] E →L[ℝ] ℝ}

/-- Let `D` be a neighborhood of `x` in a nontrivial space, and let `u ≤ 1` on `D` have the property
`HasFreeComparison D u`. If `u` has the second-order expansion `jetModel x c l P` at `x`, with
error `o(‖z - x‖²)`, then the Levi form of this expansion cannot be bounded below by `κ ‖w‖²`
with `κ > 0`. -/
theorem no_strict_model [Nontrivial E] (hD : D ∈ 𝓝 x) (hU : ∀ z ∈ D, u z ≤ 1)
    (hf : HasFreeComparison D u)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 x,
      |u z - jetModel x c l P z| ≤ ε * ‖z - x‖ ^ 2) (hκ : 0 < κ)
    (hl : ∀ w : E, κ * ‖w‖ ^ 2 ≤ leviValue (jetModel x c l P) x w) :
    False := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let J := jetModel x c l P
  have hJ : ContDiff ℝ 2 J := jetModel_contDiff.of_le (by simp)
  have hre := he (κ / 8) (by positivity)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hD hre)
  let ρ := δ / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hball : closedBall x ρ ⊆ D := fun z hz => (hδsub ((closedBall_subset_ball (by dsimp [ρ]; linarith)) hz)).1
  have hrem (z : E) (hz : z ∈ closedBall x ρ) : |u z - J z| ≤ κ / 8 * ‖z - x‖ ^ 2 :=
    (hδsub ((closedBall_subset_ball (by dsimp [ρ]; linarith)) hz)).2
  let q : E → ℝ := fun z => J z + (-(κ / 2)) * ‖z - x‖ ^ 2 + κ / 4 * ρ ^ 2
  have hn : ContDiff ℝ 2 (fun z : E => ‖z - x‖ ^ 2) := (contDiff_id.sub contDiff_const).norm_sq ℂ
  have hq : ContDiff ℝ 2 q := (hJ.add (contDiff_const.mul hn)).add contDiff_const
  have hlev (z w : E) : κ / 2 * ‖w‖ ^ 2 ≤ leviValue q z w := by
    have hj : leviValue J z w = leviValue J x w := by
      simp only [J, leviValue, jetModel_second]
    have hquad : ContDiff ℝ 2 (fun z : E => (-(κ / 2)) * ‖z - x‖ ^ 2) := contDiff_const.mul hn
    have h1 := leviValue_add (p := z) (hJ.add hquad).contDiffAt
      ((contDiff_const : ContDiff ℝ 2 (fun _ : E => κ / 4 * ρ ^ 2)).contDiffAt) w
    have h2 := leviValue_add (p := z) hJ.contDiffAt hquad.contDiffAt w
    have h3 := leviValue_const_mul (p := z) (-(κ / 2)) hn.contDiffAt w
    have hzero : leviValue (fun _ : E => κ / 4 * ρ ^ 2) z w = 0 := by simp [leviValue, secondReal]
    change κ / 2 * ‖w‖ ^ 2 ≤ leviValue (fun z : E => J z + (-(κ / 2)) * ‖z - x‖ ^ 2 + κ / 4 * ρ ^ 2) z w
    rw [h1, hzero, add_zero, h2, h3, leviValue_norm_sub_sq, hj]
    linarith [hl w]
  have hqpos (z : E) (_ : z ∈ ball x ρ) : 0 < leviValue q z v := by
    have hvnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hh := hlev z v
    nlinarith
  have hsphere (z : E) (hz : z ∈ sphere x ρ) : q z < u z := by
    have hz' : z ∈ closedBall x ρ := sphere_subset_closedBall hz
    have hd : ‖z - x‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hz
    have hh := hrem z hz'
    rw [abs_le] at hh
    dsimp [q]
    rw [hd] at hh ⊢
    have hpos : 0 < κ * ρ ^ 2 := mul_pos hκ (sq_pos_of_pos hρ)
    linarith
  have hq1 : ∀ z ∈ ball x ρ, q z ≤ 1 := by
    apply strict_levi_ball_bound (v := v) hq hqpos
    intro z hz
    exact le_of_lt ((hsphere z hz).trans_le (hU z (hball (sphere_subset_closedBall hz))))
  have hqu : q x ≤ u x := hf x ρ hρ hball q hq.continuous (isPSHOn_of_levi hq
    (fun z _ w => le_trans (by positivity : 0 ≤ κ / 2 * ‖w‖ ^ 2) (hlev z w))) hq1 hsphere
  have hxrem := hrem x (mem_closedBall_self hρ.le)
  have hxeq : u x = J x := by
    have hh : u x - J x = 0 := by simpa using hxrem
    linarith
  have hpos : 0 < κ / 4 * ρ ^ 2 := by positivity
  dsimp [q] at hqu
  simp only [sub_self, norm_zero] at hqu
  linarith

end KahlerExtension
