module

public import KahlerExtension.Contact.Configuration.ContactBall

/-!
# A strict boundary gap with a positive Levi margin

Subtract half of the quadratic Levi margin in Lemma 5.6
and add a constant so that the center value is positive.
-/

public section

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {q : E → ℝ} {U G : Set E} {p : E} {r : ℝ}

/-- Let `q` be smooth near the closed ball about `p`, with a common positive Levi bound there on
an open family of two-planes. If `q p = 0`, `p ∉ G` and `q ≤ 0` at the points of the sphere
outside `G`, then some function makes the same ball a contact ball for `G` inside `U`. -/
theorem HasPositivePlanes.contact_ball (h : HasPositivePlanes q (closedBall p r))
    (hn : p ∉ G) (hr : 0 < r) (hs : closedBall p r ⊆ U)
    (hq : ∀ z ∈ closedBall p r, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ q y) (hz : q p = 0)
    (hb : ∀ z ∈ sphere p r, z ∉ G → q z ≤ 0) :
    ∃ f : E → ℝ, IsContactBall U G p r f := by
  obtain ⟨c, hc, W, hW, hWne, hplanes⟩ := h
  let f : E → ℝ := fun z => q z + (-c / 2) * ‖z - p‖ ^ 2 + c * r ^ 2 / 4
  have hnorm (z : E) : ContDiffAt ℝ ∞ (fun z : E => ‖z - p‖ ^ 2) z :=
    ((contDiffAt_id : ContDiffAt ℝ ∞ (fun z : E => z) z).sub contDiffAt_const).norm_sq ℂ
  have hf (z : E) (hz : z ∈ closedBall p r) : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y := by
    filter_upwards [hq z hz] with y hy
    exact (hy.add (contDiffAt_const.mul (hnorm y))).add contDiffAt_const
  have hlevi (z : E) (hz : z ∈ closedBall p r) (v : E) :
      leviValue f z v = leviValue q z v - (c / 2) * ‖v‖ ^ 2 := by
    dsimp [f]
    rw [leviValue_add (((hq z hz).self_of_nhds.of_le (by simp)).add
      (contDiffAt_const.mul ((hnorm z).of_le (by simp)))) contDiffAt_const,
      leviValue_add ((hq z hz).self_of_nhds.of_le (by simp))
        (contDiffAt_const.mul ((hnorm z).of_le (by simp))),
      leviValue_const_mul _ ((hnorm z).of_le (by simp)),
      leviValue_norm_sub_sq, leviValue_const]
    ring
  refine ⟨f, hs (mem_closedBall_self hr.le), hn, hr, hs, hf, ?_, ?_, ?_⟩
  · dsimp [f]
    simp [hz]
    positivity
  · intro z hzs hzg
    have hqz := hb z hzs hzg
    have hdist : ‖z - p‖ = r := by simpa [mem_sphere, dist_eq_norm] using hzs
    dsimp [f]
    rw [hdist]
    nlinarith [sq_pos_of_pos hr]
  · refine ⟨c / 2, by positivity, W, hW, hWne, ?_⟩
    intro a ha
    obtain ⟨P, hP, ha1, ha2, hbound⟩ := hplanes a ha
    refine ⟨P, hP, ha1, ha2, ?_⟩
    intro z hz v hv
    rw [hlevi z hz v]
    have hh := hbound z hz v hv
    linarith

end KahlerExtension
