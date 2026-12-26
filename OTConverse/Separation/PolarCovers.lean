module

public import OTConverse.Separation.LineCover
public import OTConverse.Plane.Obstruction.LogKernel
public import OTConverse.Plane.Obstruction.ConvexPSH
public import OTConverse.Plane.Polar

/-!
# Logarithmic covers give polar sections

Average the truncated logarithms about the centers of the covering
discs. The radius is fixed as soon as the stage and the upper bound
on the number of centers are known. This gives the polarity step of
Proposition 7.3 without a choice of coordinates common to different lines.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology KahlerExtension

namespace OTConverse

/-- A radius small enough for the mean of at most m logarithmic
kernels to have depth growing with j. -/
def coverRadius (j m : ℕ) : ℝ := Real.exp (-(j : ℝ) * m)

/-- Every prescribed radius is strictly positive. -/
theorem coverRadius_pos (j m : ℕ) : 0 < coverRadius j m := Real.exp_pos _

private theorem coverRadius_le_one (j m : ℕ) : coverRadius j m ≤ 1 := by
  rw [coverRadius, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)

private def kernels (K : Set ℂ) : Set (ℂ → ℝ) :=
  {f | ∃ c ∈ K, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ f = fun z => Real.log (max δ (dist z c))}

private theorem cover_depth {K : Set ℂ} {R M : ℝ} (hR : 0 < R) (hb : ∀ z ∈ K, ‖z‖ ≤ R)
    {j m : ℕ} (hj : M + (2 * R + 1) < j)
    {s : Finset ℂ} (hs : s.Nonempty) (hcard : s.card ≤ m)
    (hc : ∀ c ∈ s, c ∈ K) (hcw : ∀ z ∈ K, ∃ c ∈ s, dist z c < coverRadius j m) :
    ∃ f ∈ convexHull ℝ (kernels K), ∀ z ∈ K, f z ≤ -M := by
  classical
  let k (c z : ℂ) : ℝ := Real.log (max (coverRadius j m) (dist z c))
  have hpos : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  refine ⟨s.centerMass (fun _ => (1 : ℝ)) k, ?_, ?_⟩
  · exact s.centerMass_mem_convexHull (fun _ _ => zero_le_one) (by simpa using hpos)
      (fun c h => ⟨c, hc c h, coverRadius j m, coverRadius_pos j m,
        coverRadius_le_one j m, rfl⟩)
  intro z hz
  obtain ⟨c, hcs, hzc⟩ := hcw z hz
  have heq : k c z = -(j : ℝ) * m := by
    unfold k
    rw [max_eq_left hzc.le, coverRadius, Real.log_exp]
  have hle (b : ℂ) (hbs : b ∈ s) : k b z ≤ 2 * R + 1 := by
    have hd : dist z b ≤ 2 * R := by
      rw [dist_eq_norm]
      linarith [norm_sub_le z b, hb z hz, hb b (hc b hbs)]
    exact (Real.log_le_self (le_trans (coverRadius_pos j m).le (le_max_left _ _))).trans
      (max_le (by linarith [coverRadius_le_one j m]) (by linarith))
  have hr : ∑ b ∈ s.erase c, k b z ≤ (s.card : ℝ) * (2 * R + 1) := by
    have hh := (s.erase c).sum_le_card_nsmul (fun b => k b z) (2 * R + 1)
      (fun b h => hle b (Finset.mem_of_mem_erase h))
    simp only [nsmul_eq_mul] at hh
    apply hh.trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) (by positivity)
  have hsum : (∑ b ∈ s, k b z) ≤ s.card * (-M) := by
    rw [← s.sum_erase_add (fun b => k b z) hcs, heq]
    have hm : (s.card : ℝ) ≤ m := by exact_mod_cast hcard
    linarith [mul_le_mul_of_nonneg_right hj.le hpos.le,
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) j)]
  simp only [Finset.centerMass, Finset.sum_const, nsmul_eq_mul, mul_one,
    one_smul, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  exact (inv_mul_le_iff₀ hpos).mpr hsum

/-- If a bounded planar set admits covers at every prescribed logarithmic
depth, it has a single global subharmonic pole function. -/
theorem polar_of_covers {K : Set ℂ} (hb : Bornology.IsBounded K)
    (h : ∀ j : ℕ, ∃ m : ℕ, 0 < m ∧ ∃ s : Finset ℂ, s.card ≤ m ∧
      (∀ c ∈ s, c ∈ K) ∧ ∀ z ∈ K, ∃ c ∈ s, dist z c < coverRadius j m) : IsPluripolar K := by
  by_cases hn : K.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact isPluripolar_empty
  obtain ⟨R, hR, hK⟩ := hb.exists_pos_norm_le
  let p : ℂ := ((R + 2 : ℝ) : ℂ)
  have hp : ‖p‖ = R + 2 := by
    unfold p
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply polar_of_deep_convex_combinations (p := p) (S := kernels K)
    _ _ (fun n => n + 2 * R + 12) (fun n => by positivity)
  · intro n f hf z hz
    obtain ⟨c, hc, δ, hδ, hδ', rfl⟩ := hf
    have hz' : ‖z‖ ≤ (n : ℝ) + R + 10 := by
      rcases hz with hz | hz
      · have hh := mem_ball.mp hz
        rw [dist_eq_norm] at hh
        linarith [norm_sub_norm_le z p, Nat.cast_nonneg (α := ℝ) n]
      · rw [mem_ball, dist_zero_right] at hz
        linarith
    dsimp
    apply (Real.log_le_self (le_trans hδ.le (le_max_left _ _))).trans
    apply max_le
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    · rw [dist_eq_norm]
      linarith [norm_sub_le z c, hK c hc]
  · intro M
    obtain ⟨j, hj⟩ := exists_nat_gt (M + (2 * R + 1))
    obtain ⟨m, _, s, hs, hc, hcw⟩ := h j
    obtain ⟨z, hz⟩ := hn
    obtain ⟨c, hcs, _⟩ := hcw z hz
    exact cover_depth hR hK hj ⟨c, hcs⟩ hs hc hcw
  · rintro f ⟨c, _, δ, hδ, _, rfl⟩
    exact truncated_log_distance_psh c hδ
  · rintro f ⟨c, hc, δ, _, _, rfl⟩
    apply Real.log_nonneg
    apply le_trans _ (le_max_right _ _)
    rw [dist_eq_norm]
    linarith [norm_sub_norm_le p c, hK c hc]

/-- Polarity in every affine line for the limiting compact set of the
construction. -/
theorem polar_sections_of_covers {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : Set E} (hA : Bornology.IsBounded A)
    (h : ∀ j : ℕ, ∃ m : ℕ, 0 < m ∧ HasLineCovers A m (coverRadius j m))
    (a : E) (L : ℂ →ₗᵢ[ℂ] E) : IsPolar (sectionMap a L ⁻¹' A) := by
  apply isPolar_of_isPluripolar
  apply polar_of_covers ((sectionMap_isometry a L).antilipschitzWith.isBounded_preimage hA)
  intro j
  obtain ⟨m, hm, hh⟩ := h j
  exact ⟨m, hm, hh a L⟩

end OTConverse
