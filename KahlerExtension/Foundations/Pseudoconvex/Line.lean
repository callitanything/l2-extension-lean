module

public import KahlerExtension.Foundations.Pseudoconvex.Barrier
public import KahlerExtension.Foundations.Plurisubharmonic.DiscSquare

/-!
# Pseudoconvexity in complex dimension one

The one-dimensional step of Theorem 1.1. At a nearest point of the
complement the inverse square of the distance has a holomorphic support
in the sense of the first lemma.
-/

public section

noncomputable section

open MeasureTheory
open Set Topology Metric

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {D : Set E}

/-- Let `u` be a continuous real function on `D`. If for each `x ∈ D` there is a holomorphic
function `f` on `D` with `‖f‖² ≤ u` on `D` and equality at `x`, then `u` is plurisubharmonic on
`D`. -/
theorem isPSHOn_of_norm_sq_support {u : E → ℝ} (hc : ContinuousOn u D)
    (hs : ∀ x ∈ D, ∃ f : E → ℂ, DifferentiableOn ℂ f D ∧ ‖f x‖ ^ 2 = u x ∧
      ∀ z ∈ D, ‖f z‖ ^ 2 ≤ u z) :
    IsPSHOn (fun z => (u z : EReal)) D := by
  have hcont : ContinuousOn (fun z => (u z : EReal)) D :=
    continuous_coe_real_ereal.continuousOn.comp hc (mapsTo_univ _ _)
  refine ⟨hcont.upperSemicontinuousOn, (fun z hz => EReal.coe_lt_top _), ?_⟩
  intro x v hd M hM
  have hx : x ∈ D := by simpa using hd 0 (by simp)
  obtain ⟨f, hf, hfx, hfbound⟩ := hs x hx
  have hp := isPSHOn_norm_sq hf
  have hbound : ∀ a : ℂ, ‖a‖ ≤ 1 → (↑(‖f (x + a • v)‖ ^ 2) : EReal) ≤ M := by
    intro a ha
    exact (EReal.coe_le_coe_iff.mpr (hfbound _ (hd a ha))).trans (hM a ha)
  calc
    _ ≤ ∫⁻ a : Circle, deficit M (fun z => (↑(‖f z‖ ^ 2) : EReal)) (x + (a : ℂ) • v) ∂circleLaw := by
      apply lintegral_mono
      intro a
      apply EReal.toENNReal_le_toENNReal
      exact EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.mpr (hfbound _ (hd a (by simp))))
    _ ≤ deficit M (fun z => (↑(‖f z‖ ^ 2) : EReal)) x := hp.2.2 x v hd M hbound
    _ = _ := by simp only [deficit, hfx]

variable [FiniteDimensional ℂ E]

/-- Every bounded open set in a complex inner product space of dimension one is pseudoconvex. -/
theorem isPseudoconvex_of_finrank_one (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hr : Module.finrank ℂ E = 1) : IsPseudoconvex D := by
  let : Nontrivial E := Module.finrank_pos_iff.mp (by rw [hr]; omega)
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hne : Dᶜ.Nonempty := by
    by_contra hn
    have hu : D = univ := by simpa using (Set.not_nonempty_iff_eq_empty.mp hn)
    exact NormedSpace.unbounded_univ ℂ E (hu ▸ hb)
  let b : OrthonormalBasis (Fin 1) ℂ E := (stdOrthonormalBasis ℂ E).reindex (finCongr hr)
  let e : E →L[ℂ] ℂ := (innerSL ℂ) (b 0)
  have he (z : E) : ‖e z‖ = ‖z‖ := by
    have hh := b.sum_sq_norm_inner_right z
    simp only [Fin.sum_univ_one] at hh
    change ‖e z‖ ^ 2 = ‖z‖ ^ 2 at hh
    nlinarith [norm_nonneg (e z), norm_nonneg z]
  refine ⟨hD, boundaryBarrier D, continuousOn_boundaryBarrier hD hne, ?_, ?_⟩
  · apply isPSHOn_of_norm_sq_support (continuousOn_boundaryBarrier hD hne)
    intro x hx
    obtain ⟨a, ha, hdist⟩ := hD.isClosed_compl.exists_infDist_eq_dist hne x
    have hneq (z : E) (hz : z ∈ D) : e (z - a) ≠ 0 := by
      intro hzero
      have : z - a = 0 := norm_eq_zero.mp (by rw [← he, hzero, norm_zero])
      exact ha (by simpa [sub_eq_zero.mp this] using hz)
    let f : E → ℂ := fun z => (e (z - a))⁻¹
    refine ⟨f, ?_, ?_, ?_⟩
    · apply DifferentiableOn.inv
      · exact e.differentiable.comp (differentiable_id.sub_const a) |>.differentiableOn
      · exact hneq
    · simp only [f, norm_inv, he, ← inv_pow, boundaryBarrier, hdist, dist_eq_norm]
    · intro z hz
      have hp : 0 < infDist z Dᶜ := (hD.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hz)
      have hle : infDist z Dᶜ ≤ ‖z - a‖ := by simpa [dist_eq_norm] using infDist_le_dist_of_mem ha
      have hnorm : 0 < ‖z - a‖ := lt_of_lt_of_le hp hle
      simp only [f, norm_inv, he, ← inv_pow, boundaryBarrier]
      rw [inv_pow, inv_pow]
      apply (inv_le_inv₀ (sq_pos_of_pos hnorm) (sq_pos_of_pos hp)).2
      nlinarith
  · intro c
    exact compact_sublevel_boundaryBarrier hD hne hb c

end KahlerExtension
