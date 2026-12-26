module

public import KahlerExtension.Foundations.Plurisubharmonic.UpperCompact
public import KahlerExtension.Foundations.Plurisubharmonic.DeficitLsc
public import KahlerExtension.Foundations.Pseudoconvex.Line
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Plurisubharmonic functions on discs and balls

The estimate at the center works in the ambient space and on a planar
section. In particular it detects nonextension of a function that vanishes
on an outer shell and is positive at an interior point. The squared norm
provides the quadratic term used to make plurisubharmonic weights strict.
-/

public section

noncomputable section

open Set Metric MeasureTheory KahlerExtension

namespace OTConverse

/-- A plurisubharmonic function at the center of a disc is bounded by its
boundary upper bound. The auxiliary real bound `M` on the closed disc is
only used to evaluate the nonnegative deficit. -/
theorem psh_disc_center_le_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : Set E} {ψ : E → EReal} (hp : IsPSHOn ψ G) {x v : E}
    (hd : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • v ∈ G)
    {M : ℝ} (hM : ∀ a : ℂ, ‖a‖ ≤ 1 → ψ (x + a • v) ≤ (M : EReal))
    {c : EReal} (hc : ∀ a : Circle, ψ (x + (a : ℂ) • v) ≤ c) : ψ x ≤ c := by
  by_contra! h
  have hx : ψ x ≤ (M : EReal) := by simpa using hM 0 (by simp)
  apply (deficit_lt_deficit h hx).not_ge
  calc
    _ = ∫⁻ _ : Circle, ((M : EReal) - c).toENNReal ∂circleLaw := by simp
    _ ≤ ∫⁻ a : Circle, deficit M ψ (x + (a : ℂ) • v) ∂circleLaw :=
      lintegral_mono fun a => EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (hc a))
    _ ≤ deficit M ψ x := hp.2.2 x v hd M hM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The squared norm on a complex inner product space is plurisubharmonic
on every subset. A norming functional supplies the holomorphic support. -/
theorem isPSHOn_norm_sq_id (D : Set E) :
    IsPSHOn (fun z => (↑(‖z‖ ^ 2) : EReal)) D := by
  refine isPSHOn_of_norm_sq_support (u := fun z : E => ‖z‖ ^ 2) (by fun_prop) ?_
  intro x _
  obtain ⟨f, hf, he⟩ := exists_dual_vector'' ℂ x
  refine ⟨f, f.differentiable.differentiableOn, ?_, fun z _ => ?_⟩
  · simp [he]
  · exact pow_le_pow_left₀ (norm_nonneg _)
      ((f.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hf)) 2

/-- An upper bound on a sphere also bounds the value at its center,
provided the plurisubharmonic function is defined on the full closed ball.
The boundary bound may be minus infinity. -/
theorem psh_le_of_le_on_sphere [Nontrivial E] [ProperSpace E] {D : Set E} {ψ : E → EReal}
    (hp : IsPSHOn ψ D) {x : E} {r : ℝ} (hr : 0 ≤ r) (hs : closedBall x r ⊆ D)
    {c : EReal} (hc : ∀ z ∈ sphere x r, ψ z ≤ c) : ψ x ≤ c := by
  obtain ⟨v, hv⟩ := exists_norm_eq E hr
  have hd (a : ℂ) (ha : ‖a‖ ≤ 1) : x + a • v ∈ closedBall x r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hv]
    exact mul_le_of_le_one_left hr ha
  obtain ⟨M, _, hM⟩ := hp.compact_bound (isCompact_closedBall x r) hs
  apply psh_disc_center_le_of_bound hp (v := v) (fun a ha => hs (hd a ha))
    (fun a ha => hM _ (hd a ha))
  exact fun a => hc _ (by simp [norm_smul, hv])

end OTConverse
