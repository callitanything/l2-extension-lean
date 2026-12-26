module

public import OTConverse.Basic.Coordinates
public import OTConverse.Lines.Geometry
public import OTConverse.Plane.Removal
public import KahlerExtension.Foundations.Plurisubharmonic.UpperCompact
import Mathlib.Analysis.Complex.AbsMax

/-!
# Discs with boundaries in the original domain

In the circle argument of Theorem 4.1, translate one fixed disc so
that its center is the point being tested. Compactness gives a single
neighborhood of all the translated boundaries on which the weight
has a fixed upper bound.
-/

public section

noncomputable section

open Set Metric Filter Topology KahlerExtension

namespace OTConverse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D G : Set E} {x : E} {φ : E → EReal}

/-- A disc centered at a reached omitted point can be chosen inside the
ambient set with its full boundary in the original set. -/
theorem LineDefects.exists_disc (h : LineDefects D G) (hD : IsOpen D) (hG : IsOpen G)
    (hx : x ∈ G \ D) (hd : x ∈ closure D) :
    ∃ (L : ℂ →ₗᵢ[ℂ] E) (r : ℝ), 0 < r ∧
      MapsTo (sectionMap x L) (closedBall 0 r) G ∧ MapsTo (sectionMap x L) (sphere 0 r) D := by
  obtain ⟨R, hR, hb⟩ := Metric.isOpen_iff.mp hG x hx.1
  obtain ⟨y, hy, hyD⟩ := (mem_closure_iff_nhds.mp hd) _ (ball_mem_nhds x hR)
  have hyx : y ≠ x := fun he => hx.2 (he ▸ hyD)
  obtain ⟨L, hL⟩ := exists_line_through hyx
  let U := sectionMap x L ⁻¹' D
  have hu : IsOpen U := hD.preimage (sectionMap_isometry x L).continuous
  have hs : ball 0 R ⊆ sectionMap x L ⁻¹' G := by
    intro t ht
    apply hb
    simpa [sectionMap, dist_eq_norm] using ht
  have hn : (ball 0 R ∩ U).Nonempty := by
    refine ⟨(‖y - x‖ : ℂ), ?_, show sectionMap x L _ ∈ D from hL.symm ▸ hyD⟩
    simpa [dist_eq_norm] using hy
  have hpol := h x L _ isOpen_ball ((convex_ball 0 R).isConnected ⟨0, mem_ball_self hR⟩) hs hn
  have ht : closedBall (0 : ℂ) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (half_lt_self hR)
  let K := closedBall (0 : ℂ) (R / 2) ∩ Uᶜ
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right hu.isClosed_compl
  have hp : IsPluripolar K := hpol.mono fun _ hz => ⟨ht hz.1, hz.2⟩
  obtain ⟨r, hr, hrR, hd'⟩ := exists_sphere_disjoint_of_polar hc hp 0 (half_pos hR)
  refine ⟨L, r, hr, (closedBall_subset_closedBall hrR.le).trans (ht.trans hs), ?_⟩
  intro z hz
  by_contra hn'
  exact (disjoint_left.mp hd' hz)
    ⟨closedBall_subset_closedBall hrR.le (sphere_subset_closedBall hz), hn'⟩

/-- All small translates of the disc work simultaneously. A ball of
uniform radius about each boundary point stays in the original set,
where the given weight is bounded above by the same real number. -/
theorem LineDefects.discs_with_bound [FiniteDimensional ℂ E] (h : LineDefects D G)
    (hD : IsOpen D) (hG : IsOpen G) (hx : x ∈ G \ D) (hd : x ∈ closure D)
    (hp : IsPSHOn φ D) :
    ∃ U ∈ 𝓝 x, ∃ (L : ℂ →ₗᵢ[ℂ] E) (r ρ M : ℝ), 0 < r ∧ 0 < ρ ∧ ∀ p ∈ U,
      MapsTo (sectionMap p L) (closedBall 0 r) G ∧
      ∀ b ∈ sphere (0 : ℂ) r, ∀ y ∈ ball (sectionMap p L b) ρ, y ∈ D ∧ φ y ≤ (M : EReal) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨L, r, hr, hg, hd'⟩ := h.exists_disc hD hG hx hd
  have hc := (sectionMap_isometry x L).continuous
  have hK := (isCompact_closedBall (0 : ℂ) r).image hc
  have hS := (isCompact_sphere (0 : ℂ) r).image hc
  obtain ⟨a, ha, haG⟩ := hK.exists_cthickening_subset_open hG hg.image_subset
  obtain ⟨d, hd, hdD⟩ := hS.exists_cthickening_subset_open hD hd'.image_subset
  obtain ⟨M, _, hM⟩ := hp.compact_bound hS.cthickening hdD
  refine ⟨ball x (min a (d / 2)), ball_mem_nhds _ (lt_min ha (half_pos hd)),
    L, r, d / 2, M, hr, half_pos hd, ?_⟩
  intro p hpx
  obtain ⟨hpa, hpd⟩ := lt_min_iff.mp (mem_ball.mp hpx)
  have he (t : ℂ) : dist (sectionMap p L t) (sectionMap x L t) = dist p x :=
    dist_add_right _ _ _
  constructor
  · intro z hz
    apply haG
    exact mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hz) ((he z).trans_le hpa.le)
  · intro b hb y hy
    have ht : dist y (sectionMap x L b) ≤ d := by
      linarith [dist_triangle y (sectionMap p L b) (sectionMap x L b), mem_ball.mp hy, he b]
    have hh := mem_cthickening_of_dist_le _ _ d (sectionMap x L '' sphere 0 r)
      (mem_image_of_mem _ hb) ht
    exact ⟨hdD hh, hM y hh⟩

/-- A holomorphic function normalized at the center has modulus at least
one somewhere on the boundary of a closed disc in its domain. -/
theorem exists_boundary_point {F : E → ℂ} (hF : DifferentiableOn ℂ F G) {p : E}
    (hn : F p = 1) {L : ℂ →ₗᵢ[ℂ] E} {r : ℝ} (hr : 0 < r)
    (hs : MapsTo (sectionMap p L) (closedBall 0 r) G) :
    ∃ b ∈ sphere (0 : ℂ) r, 1 ≤ ‖F (sectionMap p L b)‖ := by
  have hg := hF.comp (differentiable_sectionMap p L).differentiableOn hs
  obtain ⟨b, hb, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    isBounded_ball ⟨0, mem_ball_self hr⟩ (hg.diffContOnCl_ball Subset.rfl)
  rw [frontier_ball 0 hr.ne'] at hb
  refine ⟨b, hb, ?_⟩
  simpa [Function.comp, sectionMap, hn] using hmax (subset_closure (mem_ball_self hr))

end OTConverse
