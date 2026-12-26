module

public import OTConverse.Weights.Discs
public import OTConverse.Weights.Point
public import KahlerExtension.Foundations.Plurisubharmonic.BallMean

/-!
# The circle bound for one weight

On the boundary of each translated disc the continued function has
modulus at least one at some point. A fixed ball about that point
gives a lower bound for the mass of the datum, either in the line or
in the ambient space. Its comparison with the point estimate gives the
local upper bound needed in Theorem 4.1.

For `ExtendsLines.locally_bounded` the ambient holomorphic extension of
the line datum has no norm estimate. We therefore continue all holomorphic
functions. For `HasPointEstimate.locally_bounded_of_continuation` the point
estimate already gives finite integral, so `ExtendsWeightedL2` suffices.
-/

public section

noncomputable section

open Set Metric Filter Topology MeasureTheory Module KahlerExtension
open scoped ENNReal NNReal

namespace OTConverse

private theorem upper_bound_of_mass {m : ℝ≥0∞} (hm : 0 < m) (hm' : m ≠ ∞)
    (M : ℝ) (C : ℝ≥0) :
    ∃ B : ℝ, ∀ t : EReal, t < ⊤ → t ≠ ⊥ →
      m ≤ EReal.exp M * ((C : ℝ≥0∞) * EReal.exp (-t)) → t ≤ (B : EReal) := by
  let K : ℝ≥0∞ := EReal.exp M * C
  have hk : K ≠ ∞ := ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top
  let B := (K / m).toReal
  refine ⟨B, ?_⟩
  intro t ht hn hh
  have h0 : EReal.exp t ≠ 0 := mt EReal.exp_eq_zero_iff.mp hn
  have hf : EReal.exp t ≠ ∞ := mt EReal.exp_eq_top_iff.mp ht.ne
  rw [EReal.exp_neg, ← mul_assoc] at hh
  have hle : EReal.exp t ≤ K / m := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hm.ne') (Or.inl hm'), mul_comm]
    exact (mul_le_mul_left hh (EReal.exp t)).trans_eq (by
      rw [mul_assoc, mul_comm (EReal.exp t)⁻¹, ENNReal.mul_inv_cancel h0 hf, mul_one])
  rw [← EReal.exp_le_exp_iff, EReal.exp_coe]
  have hB : B ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
  exact hle.trans ((ENNReal.ofReal_toReal (ENNReal.div_ne_top hk hm.ne')).ge.trans
    (ENNReal.ofReal_le_ofReal hB))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {D G : Set E} {φ : E → EReal} {F : E → ℂ}

private theorem volume_le_weighted {b : E} {ρ M : ℝ} (hF : DifferentiableOn ℂ F D)
    (hb : 1 ≤ ‖F b‖) (h : ∀ y ∈ ball b ρ, y ∈ D ∧ φ y ≤ (M : EReal)) :
    complexVolume E (ball (0 : E) ρ) ≤
      EReal.exp M * weightedIntegral (complexVolume E) D F φ := by
  have hs : ball b ρ ⊆ D := fun y hy => (h y hy).1
  have hone : 1 ≤ ENNReal.ofReal (‖F b‖ ^ 2) := by
    simpa using ENNReal.ofReal_le_ofReal (one_le_pow₀ hb (n := 2))
  have hu := unweighted_le_of_le (μ := complexVolume E) (f := F) measurableSet_ball
    (fun y hy => (h y hy).2)
  exact (le_mul_of_one_le_left' hone).trans ((norm_sq_mul_ball_le hF hs).trans
    (hu.trans (mul_le_mul_right (weightedIntegral_mono_set hs) _)))

omit [MeasurableSpace E] [BorelSpace E] in
/-- Qualitative line extension for one weight bounds it locally from above
at every omitted point reached by the original domain, provided all holomorphic
functions extend to the ambient domain. -/
theorem ExtendsLines.locally_bounded (he : ExtendsLines D φ) (hD : IsBoundedDomain D)
    (hG : IsEnvelope D G) (h : LineDefects D G) (hp : IsPSHOn φ D)
    {x : E} (hx : x ∈ G \ D) (hd : x ∈ closure D) :
    ∃ U ∈ 𝓝 x, BoundedAboveOn φ (U ∩ D) := by
  obtain ⟨U, hu, L, r, ρ, M, hr, hρ, hc⟩ :=
    h.discs_with_bound hD.isOpen hG.pseudoconvex.isOpen hx hd hp
  let C := otConstant 1 (diam D)
  obtain ⟨B, hB⟩ := upper_bound_of_mass (measure_ball_pos (complexVolume ℂ) 0 hρ)
    measure_ball_ne_top M C
  refine ⟨U, hu, B, ?_⟩
  rintro p ⟨hpu, hpd⟩
  by_cases hf : φ p = ⊥
  · simp [hf]
  apply hB _ (hp.2.1 p hpd) hf
  let i := sectionMap p L
  have hi : Isometry i := sectionMap_isometry p L
  have hi0 : i 0 = p := by simp [i, sectionMap]
  obtain ⟨f, hi', hf0, hint⟩ := line_point_estimate hD.isOpen hD.isBounded hp hpd hf L
  have hmass : weightedIntegral (complexVolume ℂ) (i ⁻¹' D) f (φ ∘ i) ≤
      (C : ℝ≥0∞) * EReal.exp (-φ p) := by
    simpa [C, i, Function.comp, sectionMap] using hint
  have h0 : (0 : ℂ) ∈ i ⁻¹' D := show i 0 ∈ D from hi0.symm ▸ hpd
  have hfin := hmass.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (point_weight_lt_top hf))
  obtain ⟨g, hg, hgf⟩ := he p L ⟨0, h0⟩ f hi' hfin
  obtain ⟨H, hH, hHg⟩ := hG.extendsHolomorphic g hg
  have hHf : EqOn (H ∘ i) f (i ⁻¹' D) :=
    fun _ hz => (hHg hz).trans (hgf hz)
  have hHp : H p = 1 := by simpa [hi0] using (show H (i 0) = 1 from (hHf h0).trans hf0)
  obtain ⟨b, hb, hnorm⟩ := exists_boundary_point hH hHp hr (hc p hpu).1
  have hs (y : ℂ) (hy : y ∈ ball b ρ) : i y ∈ D ∧ φ (i y) ≤ (M : EReal) :=
    (hc p hpu).2 b hb (i y) (by rw [mem_ball, show sectionMap p L = i from rfl, hi.dist_eq]; exact hy)
  have hf' : 1 ≤ ‖f b‖ := by
    rw [← hHf (show b ∈ i ⁻¹' D from (hs b (mem_ball_self hρ)).1)]
    exact hnorm
  exact (volume_le_weighted (φ := φ ∘ i) hi' hf' hs).trans (mul_le_mul_right hmass _)

/-- At an omitted point in the closure, the point estimate bounds the weight
locally from above if functions of finite weighted norm continue to `G`.
This version also applies when `G` is a planar domain larger than `D`. -/
theorem HasPointEstimate.locally_bounded_of_continuation (he : HasPointEstimate D φ)
    (hD : IsOpen D) (hG : IsOpen G) (h : LineDefects D G)
    (hp : IsPSHOn φ D) (hext : ExtendsWeightedL2 D G φ)
    {x : E} (hx : x ∈ G \ D) (hd : x ∈ closure D) :
    ∃ U ∈ 𝓝 x, BoundedAboveOn φ (U ∩ D) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨U, hu, L, r, ρ, M, hr, hρ, hc⟩ :=
    h.discs_with_bound hD hG hx hd hp
  obtain ⟨C, hC⟩ := he
  obtain ⟨B, hB⟩ := upper_bound_of_mass (measure_ball_pos (complexVolume E) 0 hρ)
    measure_ball_ne_top M C
  refine ⟨U, hu, B, ?_⟩
  rintro p ⟨hpu, hpd⟩
  by_cases hf : φ p = ⊥
  · simp [hf]
  apply hB _ (hp.2.1 p hpd) hf
  obtain ⟨f, hdf, hfp, hi⟩ := hC p hpd hf
  have hfin := hi.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (point_weight_lt_top hf))
  obtain ⟨H, hH, heq⟩ := hext f hdf hfin
  obtain ⟨b, hb, hh⟩ := exists_boundary_point hH ((heq hpd).trans hfp) hr (hc p hpu).1
  have hs := (hc p hpu).2 b hb
  rw [heq (hs _ (mem_ball_self hρ)).1] at hh
  exact (volume_le_weighted hdf hh hs).trans (mul_le_mul_right hi _)

/-- The point condition in Theorem 4.1 gives a local upper bound on the
weight at every omitted point of the envelope in the closure of `D`. -/
theorem HasPointEstimate.locally_bounded (he : HasPointEstimate D φ) (hD : IsOpen D)
    (hG : IsEnvelope D G) (h : LineDefects D G) (hp : IsPSHOn φ D)
    {x : E} (hx : x ∈ G \ D) (hd : x ∈ closure D) :
    ∃ U ∈ 𝓝 x, BoundedAboveOn φ (U ∩ D) :=
  he.locally_bounded_of_continuation hD hG.pseudoconvex.isOpen h hp
    (fun f hf _ => hG.extendsHolomorphic f hf) hx hd

end OTConverse
