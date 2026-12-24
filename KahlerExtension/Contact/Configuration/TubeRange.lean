module

public import KahlerExtension.Contact.Configuration.TubeCore
public import KahlerExtension.Contact.Configuration.MaxPoint

/-!
# The open discs of a tube and their radius at the maximum

The affine image at fixed parameter is an open ball. At the
maximum in the variant of Lemma 5.6 with exterior division, the nearest point of the
complement is strictly inside this ball.
-/

public section

noncomputable section

open Set Metric Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Set E} {x w : E} {g : ℂ → ℂ}

/-- At a fixed parameter z the tube maps the open unit ball onto the open ball about x + z w of
radius |exp(-g(z))|. -/
theorem tubeMap_image (x w : E) (g : ℂ → ℂ) (z : ℂ) :
    tubeMap x w g z '' (ball 0 1) = ball (x + z • w) ‖Complex.exp (-g z)‖ := by
  let c : ℂ := Complex.exp (-g z)
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : ‖v‖ < 1 := by simpa [mem_ball_zero_iff] using hv
    change dist (x + z • w + c • v) (x + z • w) < ‖c‖
    simp only [dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg v]
  · intro hp
    let v : E := c⁻¹ • (p - (x + z • w))
    have hp' : ‖p - (x + z • w)‖ < ‖c‖ := by simpa [mem_ball, dist_eq_norm] using hp
    have hv : v ∈ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff]
      dsimp [v]
      rw [norm_smul, norm_inv]
      exact (inv_mul_lt_one₀ hcn).2 hp'
    refine ⟨v, hv, ?_⟩
    dsimp [tubeMap, v]
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    abel

/-- If x + τ w lies in the open set `G`, |τ| < 1, and `contactDefect` at τ is greater than ε > 0,
then the distance from x + τ w to the complement of `G` is less than the tube radius |exp(-g(τ))|.
-/
theorem contact_radius (hG : IsOpen G) (hne : Gᶜ.Nonempty) {ε : ℝ} (hε : 0 < ε)
    {τ : ℂ} (ht : ‖τ‖ < 1) (hd : x + τ • w ∈ G)
    (hm : ε < contactDefect G x w g ε τ) :
    infDist (x + τ • w) Gᶜ < ‖Complex.exp (-g τ)‖ := by
  have hdist : 0 < infDist (x + τ • w) Gᶜ :=
    (hG.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hd)
  have ht2 : ‖τ‖ ^ 2 < 1 := by nlinarith [norm_nonneg τ]
  have hpert : ε * ‖τ‖ ^ 2 < ε := by nlinarith
  have hlog : Real.log (infDist (x + τ • w) Gᶜ) < -(g τ).re := by
    unfold contactDefect logBarrier at hm
    linarith
  rw [Complex.norm_exp, Complex.neg_re]
  exact (Real.log_lt_iff_lt_exp hdist).mp hlog

/-- If x + z w lies in the open set `G` and -log dist(x + z w, Gᶜ) < Re g(z), then every point
outside `G` has distance at least |exp(-g(z))| from x + z w. -/
theorem boundary_radius (hG : IsOpen G) (hne : Gᶜ.Nonempty) {z : ℂ}
    (hd : x + z • w ∈ G) (hb : logBarrier G (x + z • w) < (g z).re)
    {p : E} (hp : p ∉ G) :
    ‖Complex.exp (-g z)‖ ≤ ‖p - (x + z • w)‖ := by
  have hdist : 0 < infDist (x + z • w) Gᶜ :=
    (hG.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hd)
  have hlog : -(g z).re < Real.log (infDist (x + z • w) Gᶜ) := by
    unfold logBarrier at hb
    linarith
  have hbound : ‖Complex.exp (-g z)‖ < infDist (x + z • w) Gᶜ := by
    rw [Complex.norm_exp, Complex.neg_re]
    exact (Real.lt_log_iff_exp_lt hdist).mp hlog
  have hh := infDist_le_dist_of_mem (x := x + z • w) (s := Gᶜ) hp
  have he : dist (x + z • w) p = ‖p - (x + z • w)‖ := by rw [dist_comm, dist_eq_norm]
  rw [he] at hh
  exact le_trans hbound.le hh

end KahlerExtension
