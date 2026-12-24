module

public import KahlerExtension.Contact.Configuration.LogDistance

/-!
# The boundary and the small discs of a tube

In the variant of Lemma 5.6 with exterior division, compactness of the central disc gives
the small parameters directly. No uniform numerical thickness is needed.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Set E} {x w : E} {g : ℂ → ℂ}

/-- The holomorphic tube with affine base and scalar radius factor. -/
def tubeMap (x w : E) (g : ℂ → ℂ) (z : ℂ) (v : E) : E :=
  x + z • w + Complex.exp (-g z) • v

/-- If the closed disc z ↦ x + z w lies in the open set `G` and -log dist(·, Gᶜ) < Re g on its
boundary, then the tube maps every (z, v) with |z| = 1 and |v| < 1 into `G`. -/
theorem tubeMap_boundary (hG : IsOpen G) (hne : Gᶜ.Nonempty)
    (hd : ∀ z : ℂ, ‖z‖ ≤ 1 → x + z • w ∈ G)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → logBarrier G (x + z • w) < (g z).re)
    {z : ℂ} (hz : ‖z‖ = 1) {v : E} (hv : ‖v‖ < 1) :
    tubeMap x w g z v ∈ G := by
  let p : E := x + z • w
  have hp : p ∈ G := hd z (by rw [hz])
  have hdist : 0 < infDist p Gᶜ :=
    (hG.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hp)
  have hlog : -(g z).re < Real.log (infDist p Gᶜ) := by
    have hh := hb z hz
    change -Real.log (infDist p Gᶜ) < (g z).re at hh
    linarith
  have hexp : Real.exp (-(g z).re) < infDist p Gᶜ := (Real.lt_log_iff_exp_lt hdist).mp hlog
  have hmove : ‖Complex.exp (-g z) • v‖ < infDist p Gᶜ := by
    rw [norm_smul, Complex.norm_exp, Complex.neg_re]
    have hpos := Real.exp_pos (-(g z).re)
    nlinarith [norm_nonneg v]
  by_contra hn
  have hh := infDist_le_dist_of_mem (x := p) (s := Gᶜ) hn
  have he : dist p (tubeMap x w g z v) = ‖Complex.exp (-g z) • v‖ := by
    simp [tubeMap, p, dist_eq_norm]
  rw [he] at hh
  linarith

/-- If the closed disc z ↦ x + z w lies in the open set `G` and g is continuous, then for each
vector v and all sufficiently small complex s the disc z ↦ `tubeMap x w g z (s • v)`, |z| ≤ 1,
lies in `G`. The bound on s may depend on v. -/
theorem tubeMap_small (hG : IsOpen G) (hg : Continuous g)
    (hd : ∀ z : ℂ, ‖z‖ ≤ 1 → x + z • w ∈ G) (v : E) :
    ∀ᶠ s in 𝓝 (0 : ℂ), MapsTo (fun z => tubeMap x w g z (s • v)) (closedBall 0 1) G := by
  apply (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually
  intro z hz
  have hz' : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
  have hcont : Continuous (fun p : ℂ × ℂ => tubeMap x w g p.2 (p.1 • v)) := by
    unfold tubeMap
    fun_prop
  have hzero : tubeMap x w g z ((0 : ℂ) • v) ∈ G := by simpa [tubeMap] using hd z hz'
  exact hcont.continuousAt.preimage_mem_nhds (hG.mem_nhds hzero)

end KahlerExtension
