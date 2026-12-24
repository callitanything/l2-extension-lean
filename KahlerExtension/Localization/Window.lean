module

public import KahlerExtension.Foundations.MongeAmpere.RadialCut
public import KahlerExtension.Foundations.Levi.LeviContinuous
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Extending the contact function near a compact set

The function in Definition 5.5 is only specified near the closed ball.
Before taking plane restrictions it can be replaced by a global function
agreeing near the support of the cutoff. This does not alter any Levi value.
-/

public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A function q that is C² at each point of an open ball agrees on a compact subset K of the
ball with a C² function u on E, and the Levi forms of u and q agree at the points of K. -/
theorem smooth_window {p : E} {r : ℝ} {K : Set E} {q : E → ℝ}
    (hr : 0 < r) (hK : IsCompact K) (hs : K ⊆ ball p r)
    (hq : ∀ z ∈ ball p r, ContDiffAt ℝ 2 q z) :
    ∃ u : E → ℝ, ContDiff ℝ 2 u ∧
      ∀ z ∈ K, u z = q z ∧ ∀ v, leviValue u z v = leviValue q z v := by
  obtain ⟨a, ⟨ha, har⟩, hKa⟩ := exists_pos_lt_subset_ball hr hK.isClosed hs
  obtain ⟨θ, hθ, hθc, hθs, hθb, hθone, hθd⟩ := radial_cutoff p ha har
  let u : E → ℝ := fun z => θ z * q z
  have hu : ContDiff ℝ 2 u := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ ball p r
    · exact (hθ.of_le (by norm_num)).contDiffAt.mul (hq z hz)
    · have hn : z ∉ tsupport θ := fun h => hz (hθs h)
      have he : u =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with x hx
        simp [u, hx]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq he
  refine ⟨u, hu, ?_⟩
  intro z hz
  have hza : z ∈ ball p a := hKa hz
  have he : u =ᶠ[𝓝 z] q := by
    filter_upwards [isOpen_ball.mem_nhds hza] with x hx
    have hxone : θ x = 1 := hθone (ball_subset_closedBall hx)
    simp [u, hxone]
  refine ⟨he.self_of_nhds, ?_⟩
  intro v
  have he' : fderiv ℝ u =ᶠ[𝓝 z] fderiv ℝ q := by
    filter_upwards [isOpen_ball.mem_nhds hza] with x hx
    have hxEq : u =ᶠ[𝓝 x] q := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      have hyone : θ y = 1 := hθone (ball_subset_closedBall hy)
      simp [u, hyone]
    exact hxEq.fderiv_eq
  unfold leviValue secondReal
  rw [he'.fderiv_eq]

end KahlerExtension
