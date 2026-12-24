module

public import KahlerExtension.Contact.Configuration.HartogsDivision
public import KahlerExtension.Contact.Configuration.TubeRange

/-!
# Filling the tube inside the interior of the closure

The holomorphic identity in the variant of Lemma 5.6 with exterior division is continued
along one complex line through the parameter origin at a time.
-/

public section

noncomputable section

open Set Metric Topology Filter

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D G : Set E} {x w : E} {g : ℂ → ℂ}

/-- Let the closed disc z ↦ x + z w lie in the open set `G`, let g be entire with -log dist(·, Gᶜ)
< Re g on the boundary of the disc, and let `G` have a division identity at every point outside
the closure of `D`. Then for |τ| < 1 the open ball about x + τ w of radius |exp(-g(τ))| lies in
the interior of the closure of `D`. -/
theorem tube_in_interior (hG : IsOpen G) (hne : Gᶜ.Nonempty)
    (hdiv : ∀ y ∉ closure D, HasDivisionAt G y)
    (hg : Differentiable ℂ g) (hd : ∀ z : ℂ, ‖z‖ ≤ 1 → x + z • w ∈ G)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → logBarrier G (x + z • w) < (g z).re)
    {τ : ℂ} (ht : ‖τ‖ < 1) :
    ball (x + τ • w) ‖Complex.exp (-g τ)‖ ⊆ interior (closure D) := by
  apply interior_maximal ?_ isOpen_ball
  rw [← tubeMap_image x w g τ]
  rintro y ⟨v, hv, rfl⟩
  have hv' : ‖v‖ < 1 := by simpa [mem_ball_zero_iff] using hv
  have hnear : ∀ᶠ r : ℝ in 𝓝[>] 1, r * ‖v‖ < 1 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have hh : Continuous (fun r : ℝ => r * ‖v‖) := continuous_id.mul continuous_const
    exact hh.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using hv'))
  obtain ⟨R, hR, hRv⟩ : ∃ R : ℝ, 1 < R ∧ R * ‖v‖ < 1 := by
    have hh := hnear.and self_mem_nhdsWithin
    obtain ⟨R, hRv, hR⟩ := hh.exists
    exact ⟨R, hR, hRv⟩
  let S : Set ℂ := ball 0 R
  let Φ : ℂ → ℂ → E := fun s z => tubeMap x w g z (s • v)
  have hS : IsOpen S := isOpen_ball
  have h0 : (0 : ℂ) ∈ S := mem_ball_self (by linarith)
  have h1 : (1 : ℂ) ∈ S := by simpa [S, mem_ball, dist_zero_right] using hR
  have hgc : Continuous g := hg.continuous
  have hΦ : Continuous (Function.uncurry Φ) := by
    dsimp [Φ, tubeMap]
    fun_prop
  have hΦd (z : ℂ) : Differentiable ℂ (fun s => Φ s z) := by
    dsimp [Φ, tubeMap]
    fun_prop
  have hΦz (s : ℂ) : Differentiable ℂ (Φ s) := by
    dsimp [Φ, tubeMap]
    fun_prop
  have hboundary : ∀ s ∈ S, MapsTo (Φ s) (sphere (0 : ℂ) 1) G := by
    intro s hs z hz
    apply tubeMap_boundary hG hne hd hb
    · simpa [mem_sphere, dist_zero_right] using hz
    · have hs' : ‖s‖ < R := by simpa [S, mem_ball, dist_zero_right] using hs
      rw [norm_smul]
      nlinarith [norm_nonneg v]
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℂ), DifferentiableOn ℂ (Φ s) (closedBall 0 1) ∧
      MapsTo (Φ s) (closedBall 0 1) G := by
    filter_upwards [tubeMap_small hG hg.continuous hd v] with s hs
    exact ⟨(hΦz s).differentiableOn, hs⟩
  by_contra hy
  have ha := (hdiv _ hy).avoid hS (convex_ball (0 : ℂ) R).isPreconnected h0
    hΦ.continuousOn (fun z hz => (hΦd z).differentiableOn) hboundary hsmall 1 h1 τ
    (by simpa [mem_ball, dist_zero_right] using ht)
  exact ha (by simp [Φ])

end KahlerExtension
