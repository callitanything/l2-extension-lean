module

public import OTConverse.Separation.OneScale
public import KahlerExtension.Foundations.Plane.Uniform

/-!
# Rescaling a one-scale bump

The factor `r ^ 2` in `scaledBump` cancels the two inverse powers of the scale in the Levi
form. Consequently the central lower bound is unchanged by translation and rescaling.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff
open KahlerExtension

namespace OTConverse

/-- A translated bump normalized so that its central Levi lower bound is scale invariant. -/
def scaledBump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (y : E) (b : E → ℝ) (x : E) : ℝ :=
  r ^ 2 * b (((r : ℂ)⁻¹) • (x - y))

/-- The rescaled bump is smooth if the original is smooth. -/
theorem scaledBump_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (y : E) {b : E → ℝ} {N : WithTop ℕ∞} (hb : ContDiff ℝ N b) :
    ContDiff ℝ N (scaledBump r y b) := by
  let L : E →L[ℂ] E := ((r : ℂ)⁻¹) • ContinuousLinearMap.id ℂ E
  have hl : ContDiff ℝ N (fun x : E => ((r : ℂ)⁻¹) • (x - y)) := by
    change ContDiff ℝ N (fun x : E => L (x - y))
    exact (L.restrictScalars ℝ).contDiff.comp (contDiff_id.sub contDiff_const)
  exact contDiff_const.mul (hb.comp hl)

/-- The normalized scaling preserves the Levi form in the original direction. -/
theorem scaledBump_levi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℝ} (hr : 0 < r) (y x v : E) {b : E → ℝ} (hb : ContDiff ℝ 2 b) :
    leviValue (scaledBump r y b) x v =
      leviValue b (((r : ℂ)⁻¹) • (x - y)) v := by
  let L : E →L[ℂ] E := ((r : ℂ)⁻¹) • ContinuousLinearMap.id ℂ E
  let a : E := -(((r : ℂ)⁻¹) • y)
  have he (z : E) : a + L z = ((r : ℂ)⁻¹) • (z - y) := by
    dsimp [a, L]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_sub]
    abel
  have ht : ContDiff ℝ 2 (fun z : E => b (((r : ℂ)⁻¹) • (z - y))) := by
    have hh : ContDiff ℝ 2 (fun z : E => a + L z) :=
      contDiff_const.add (L.restrictScalars ℝ).contDiff
    have heq : (b ∘ fun z : E => a + L z) =
        (fun z : E => b (((r : ℂ)⁻¹) • (z - y))) := by
      funext z
      simp [he]
    rw [← heq]
    exact hb.comp hh
  have hs := leviValue_const_mul (p := x) (r ^ 2) ht.contDiffAt v
  have ha := leviValue_affine (f := b) a L x v (by simpa [he] using hb.contDiffAt)
  have hL : L v = ((r : ℂ)⁻¹) • v := by simp [L]
  change leviValue (fun z => r ^ 2 * b (((r : ℂ)⁻¹) • (z - y))) x v = _
  rw [hs]
  have hfun : (fun z : E => b (((r : ℂ)⁻¹) • (z - y))) = fun z => b (a + L z) := by
    funext z
    rw [he]
  rw [hfun, ha, he, hL, leviValue_smul]
  have hnorm : r ^ 2 * Complex.normSq ((r : ℂ)⁻¹) = 1 := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal]
    have hne : r ≠ 0 := ne_of_gt hr
    field_simp
  rw [← mul_assoc, hnorm, one_mul]

/-- The normalized bump is nonnegative. -/
theorem scaledBump_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (y x : E) {b : E → ℝ} (hb : ∀ z, 0 ≤ b z) :
    0 ≤ scaledBump r y b x := by
  exact mul_nonneg (sq_nonneg r) (hb _)

/-- The normalized bump vanishes outside the rescaled support ball. -/
theorem scaledBump_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℝ} (hr : 0 < r) (y x : E) {b : E → ℝ}
    (hb : ∀ z, 3 / 2 ≤ ‖z‖ → b z = 0) (hx : 3 / 2 * r ≤ ‖x - y‖) :
    scaledBump r y b x = 0 := by
  have hnorm : ‖((r : ℂ)⁻¹) • (x - y)‖ = ‖x - y‖ / r := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, inv_mul_eq_div]
  have he : 3 / 2 ≤ ‖((r : ℂ)⁻¹) • (x - y)‖ := by
    rw [hnorm, le_div_iff₀ hr]
    linarith
  simp [scaledBump, hb _ he]

/-- The central positive Levi lower bound persists under normalized scaling. -/
theorem scaledBump_central {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r κ : ℝ} (hr : 0 < r) (y x v : E) {b : E → ℝ} (hb : ContDiff ℝ 2 b)
    (hlev : ∀ z, ‖z‖ ≤ κ → ∀ w, ‖w‖ ^ 2 ≤ leviValue b z w)
    (hx : ‖x - y‖ ≤ κ * r) : ‖v‖ ^ 2 ≤ leviValue (scaledBump r y b) x v := by
  rw [scaledBump_levi hr y x v hb]
  apply hlev
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, inv_mul_eq_div,
    div_le_iff₀ hr]
  exact hx

/-- The normalized bump is compactly supported in finite-dimensional space. -/
theorem scaledBump_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {r : ℝ} (hr : 0 < r) (y : E) {b : E → ℝ}
    (hb : ∀ z, 3 / 2 ≤ ‖z‖ → b z = 0) : HasCompactSupport (scaledBump r y b) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y (2 * r))
  intro x hx
  change dist x y ≤ 2 * r
  by_contra hn
  have hxy : 3 / 2 * r ≤ ‖x - y‖ := by
    have hh : 2 * r < ‖x - y‖ := by simpa [dist_eq_norm, not_le] using hn
    linarith
  exact hx (scaledBump_zero hr y x hb hxy)

/-- A smooth compactly supported function has a uniform lower bound for its Levi form. -/
theorem compact_levi_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x v, -(B * ‖v‖ ^ 2) ≤ leviValue f x v := by
  obtain ⟨B, hB, h⟩ := compact_levi_bound hf.neg hc.neg
  refine ⟨B, hB, ?_⟩
  intro x v
  have hh := h x v
  have he : leviValue (-f) x v = -leviValue f x v := by
    have hneg : -f = fun z => (-1 : ℝ) * f z := by ext z; simp
    rw [hneg, leviValue_const_mul (-1) hf.contDiffAt]
    ring
  change leviValue (-f) x v ≤ B * ‖v‖ ^ 2 at hh
  rw [he] at hh
  linarith

/-- The rescaled bump has nonnegative Levi form outside the corresponding scaled
neighborhood of the exceptional set. -/
theorem scaledBump_away {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r ε : ℝ} (hr : 0 < r) (y x v : E) {b : E → ℝ} (hb : ContDiff ℝ 2 b)
    {X : Set E} (hlev : ∀ z, (∀ w ∈ X, ε ≤ dist z w) → ∀ w, 0 ≤ leviValue b z w)
    (hx : ∀ w ∈ X, r * ε ≤ dist x (y + (r : ℂ) • w)) :
    0 ≤ leviValue (scaledBump r y b) x v := by
  rw [scaledBump_levi hr y x v hb]
  apply hlev
  intro w hw
  have he : ((r : ℂ)⁻¹) • (x - y) - w =
      ((r : ℂ)⁻¹) • (x - (y + (r : ℂ) • w)) := by
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
    simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hrC, one_smul]
    abel
  rw [dist_eq_norm, he, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, inv_mul_eq_div, le_div_iff₀ hr]
  simpa [dist_eq_norm, mul_comm] using hx w hw

end OTConverse
