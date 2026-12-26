module

public import OTConverse.Separation.OneScale.BarrierBounds

/-!
# The bounded region enclosed by the barriers

Bounds on the perturbed coordinates keep the central region bounded. At its boundary at
least one real part vanishes, so the strip functions can dominate a local quadratic model
there.
-/

@[expose] public section

noncomputable section

open Set Metric Finset
open scoped BigOperators Classical

namespace OTConverse

/-- The region cut out by the barriers inside the unit ball. -/
def barrierRegion (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  ball 0 1 ∩ {z | ∀ i : Fin n × Fin 4,
    (barrierSigma (barrierCoeff n) (barrierAlpha n) i z).re < 0}

/-- The barrier region is open. -/
theorem barrierRegion_open (n : ℕ) : IsOpen (barrierRegion n) := by
  apply isOpen_ball.inter
  have he : {z : EuclideanSpace ℂ (Fin n) | ∀ i : Fin n × Fin 4,
      (barrierSigma (barrierCoeff n) (barrierAlpha n) i z).re < 0} =
      ⋂ i : Fin n × Fin 4, {z | (barrierSigma (barrierCoeff n) (barrierAlpha n) i z).re < 0} := by
    ext; simp
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt (Complex.continuous_re.comp
    (barrierSigma_smooth (barrierCoeff n) (barrierAlpha n) i).continuous) continuous_const

/-- If all barrier real parts are nonpositive, the perturbed coordinate has real and
imaginary parts bounded by the barrier scale. -/
theorem barrierCoordinate_component_bounds {n : ℕ} (z : EuclideanSpace ℂ (Fin n))
    (h : ∀ i : Fin n × Fin 4, (barrierSigma (barrierCoeff n) (barrierAlpha n) i z).re ≤ 0)
    (j : Fin n) :
    |(barrierCoordinate (barrierCoeff n) j z).re| ≤ barrierAlpha n ∧
    |(barrierCoordinate (barrierCoeff n) j z).im| ≤ barrierAlpha n := by
  have h0 := h (j, 0)
  have h1 := h (j, 1)
  have h2 := h (j, 2)
  have h3 := h (j, 3)
  simp [barrierSigma, barrierPhase, Complex.mul_re] at h0 h1 h2 h3
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

/-- On the closed unit ball the simultaneous barrier inequalities force every coordinate
to be at most three times the barrier scale. -/
theorem barrierRegion_coord_bound {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (hz : ‖z‖ ≤ 1)
    (h : ∀ i : Fin n × Fin 4, (barrierSigma (barrierCoeff n) (barrierAlpha n) i z).re ≤ 0)
    (j : Fin n) : ‖z j‖ ≤ 3 * barrierAlpha n := by
  have hparts := barrierCoordinate_component_bounds z h j
  have hq : ‖barrierCoordinate (barrierCoeff n) j z‖ ≤ 2 * barrierAlpha n := by
    calc
      _ ≤ |(barrierCoordinate (barrierCoeff n) j z).re| +
          |(barrierCoordinate (barrierCoeff n) j z).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 * barrierAlpha n := by linarith [hparts.1, hparts.2]
  have hp := barrierPerturbation_bound z hz
  have he : z j = barrierCoordinate (barrierCoeff n) j z -
      barrierPerturbation (barrierCoeff n) z := by simp [barrierCoordinate]
  rw [he]
  have ht := norm_sub_le (barrierCoordinate (barrierCoeff n) j z)
    (barrierPerturbation (barrierCoeff n) z)
  have ha := (barrierAlpha_bounds n).1
  linarith

/-- The simultaneous nonpositive barrier inequalities in the unit ball lie inside the
ball of radius one half. -/
theorem barrierRegion_bounded {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (hz : ‖z‖ ≤ 1)
    (h : ∀ i : Fin n × Fin 4, (barrierSigma (barrierCoeff n) (barrierAlpha n) i z).re ≤ 0) :
    ‖z‖ < 1 / 2 := by
  have ha := barrierAlpha_bounds n
  have hc (j : Fin n) : ‖z j‖ ≤ 3 * barrierAlpha n := barrierRegion_coord_bound z hz h j
  have hs : ‖z‖ ^ 2 ≤ 3 * barrierAlpha n * n := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _j : Fin n, 3 * barrierAlpha n := by
        apply Finset.sum_le_sum
        intro j _
        have hj := hc j
        have hn := norm_nonneg (z j)
        nlinarith [ha.2.2]
      _ = 3 * barrierAlpha n * n := by simp [mul_comm]
  nlinarith [norm_nonneg z, ha.2.1]

/-- The closure of the barrier region is contained in the ball of radius one half. -/
theorem barrierRegion_closure_bounded (n : ℕ) :
    closure (barrierRegion n) ⊆ ball 0 (1 / 2) := by
  intro z hz
  have hb : ‖z‖ ≤ 1 := by
    have hclosed : IsClosed {z : EuclideanSpace ℂ (Fin n) | ‖z‖ ≤ 1} :=
      isClosed_le continuous_norm continuous_const
    apply closure_minimal ?_ hclosed hz
    intro y hy
    have hyb : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy.1
    exact hyb.le
  have hbar (i : Fin n × Fin 4) : (barrierSigma (barrierCoeff n) (barrierAlpha n) i z).re ≤ 0 := by
    have hclosed : IsClosed {z | (barrierSigma (barrierCoeff n) (barrierAlpha n) i z).re ≤ 0} :=
      isClosed_le (Complex.continuous_re.comp
        (barrierSigma_smooth (barrierCoeff n) (barrierAlpha n) i).continuous) continuous_const
    apply closure_minimal ?_ hclosed hz
    intro y hy
    exact (hy.2 i).le
  simpa [mem_ball, dist_zero_right] using barrierRegion_bounded z hb hbar

/-- The central radius is strictly between zero and one. -/
theorem barrierCentral_radius (n : ℕ) : 0 < barrierAlpha n / 8 ∧ barrierAlpha n / 8 < 1 := by
  have h := barrierAlpha_bounds n
  constructor <;> linarith [h.1, h.2.2]

/-- Every barrier is uniformly negative on the central closed ball. -/
theorem barrierCentral_separation {n : ℕ} (z : EuclideanSpace ℂ (Fin n))
    (hz : ‖z‖ ≤ barrierAlpha n / 8) (i : Fin n × Fin 4) :
    (barrierSigma (barrierCoeff n) (barrierAlpha n) i z).re ≤ -barrierAlpha n / 2 := by
  have ha := barrierAlpha_bounds n
  have hzr := barrierCentral_radius n
  have hz1 : ‖z‖ ≤ 1 := by linarith
  have hp := barrierPerturbation_bound z hz1
  have hq : ‖barrierCoordinate (barrierCoeff n) i.1 z‖ ≤
      barrierAlpha n / 8 + barrierAlpha n / 4 := by
    dsimp [barrierCoordinate]
    have hi := PiLp.norm_apply_le z i.1
    have ht := norm_add_le (z i.1) (barrierPerturbation (barrierCoeff n) z)
    linarith
  have hr := Complex.abs_re_le_norm
    (barrierPhase i.2 * barrierCoordinate (barrierCoeff n) i.1 z)
  have hn : ‖barrierPhase i.2 * barrierCoordinate (barrierCoeff n) i.1 z‖ =
      ‖barrierCoordinate (barrierCoeff n) i.1 z‖ := by
    rw [norm_mul, (barrierPhase_spec i.2).2, one_mul]
  have hre : (barrierPhase i.2 * barrierCoordinate (barrierCoeff n) i.1 z).re ≤
      ‖barrierCoordinate (barrierCoeff n) i.1 z‖ := by
    rw [hn] at hr
    exact (le_abs_self _).trans hr
  change (barrierPhase i.2 * barrierCoordinate (barrierCoeff n) i.1 z -
    (barrierAlpha n : ℂ)).re ≤ _
  simp only [Complex.sub_re, Complex.ofReal_re]
  linarith

/-- The central closed ball lies in the region and is disjoint from every sufficiently
thin barrier strip. -/
theorem barrierCentral_in_region {n : ℕ} (z : EuclideanSpace ℂ (Fin n))
    (hz : ‖z‖ ≤ barrierAlpha n / 8) : z ∈ barrierRegion n ∧
      ∀ i : Fin n × Fin 4, barrierAlpha n / 2 ≤
        |(barrierSigma (barrierCoeff n) (barrierAlpha n) i z).re| := by
  have ha := (barrierAlpha_bounds n).1
  have hzr := (barrierCentral_radius n).2
  constructor
  · constructor
    · simpa [mem_ball, dist_zero_right] using (show ‖z‖ < 1 by linarith)
    · intro i
      have h := barrierCentral_separation z hz i
      linarith
  · intro i
    have h := barrierCentral_separation z hz i
    have hneg : (barrierSigma (barrierCoeff n) (barrierAlpha n) i z).re ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    linarith

/-- The boundary of the barrier region is compact. -/
theorem barrierRegion_frontier_compact (n : ℕ) : IsCompact (frontier (barrierRegion n)) := by
  apply (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2)).of_isClosed_subset
    isClosed_frontier
  exact frontier_subset_closure.trans ((barrierRegion_closure_bounded n).trans ball_subset_closedBall)

/-- At each boundary point one of the barrier real parts vanishes. -/
theorem barrierRegion_frontier_zero {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ frontier (barrierRegion n)) :
    ∃ i : Fin n × Fin 4, (barrierSigma (barrierCoeff n) (barrierAlpha n) i z).re = 0 := by
  have hc : z ∈ closure (barrierRegion n) := frontier_subset_closure hz
  have hb : z ∈ ball 0 1 := by
    have hh := barrierRegion_closure_bounded n hc
    exact (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)) hh
  have hbar (i : Fin n × Fin 4) : (barrierSigma (barrierCoeff n) (barrierAlpha n) i z).re ≤ 0 := by
    have hclosed : IsClosed {z | (barrierSigma (barrierCoeff n) (barrierAlpha n) i z).re ≤ 0} :=
      isClosed_le (Complex.continuous_re.comp
        (barrierSigma_smooth (barrierCoeff n) (barrierAlpha n) i).continuous) continuous_const
    apply closure_minimal ?_ hclosed hc
    intro y hy
    exact (hy.2 i).le
  by_contra hn
  have hR : z ∈ barrierRegion n := by
    refine ⟨hb, ?_⟩
    intro i
    have hne : (barrierSigma (barrierCoeff n) (barrierAlpha n) i z).re ≠ 0 := by
      intro h
      exact hn ⟨i, h⟩
    exact lt_of_le_of_ne (hbar i) hne
  have hnot : z ∉ barrierRegion n := by
    have hh : z ∉ interior (barrierRegion n) := hz.2
    simpa [(barrierRegion_open n).interior_eq] using hh
  exact hnot hR

end OTConverse
