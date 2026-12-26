module

public import OTConverse.Separation.OneScale.Strip
public import OTConverse.Separation.OneScale.ConvexProfile
public import KahlerExtension.Foundations.Potentials.Pluriharmonic

/-!
# Smooth plurisubharmonic strip functions

Compose a holomorphic function with a strip construction and smooth the positive part. The
result is smooth across the edge of the strip and retains a nonnegative Levi form.
-/

public section

noncomputable section

open Set Filter Topology
open scoped Classical ContDiff
open KahlerExtension

namespace OTConverse

/-- A smooth holomorphic map gives a smooth plurisubharmonic function that is positive
exactly in a prescribed strip around the zero set of its real part. -/
theorem exists_smooth_psh_strip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {q : E → ℂ} (hq : Differentiable ℂ q) (hqs : ContDiff ℝ ∞ q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : E → ℝ, ContDiff ℝ ∞ s ∧ IsPSHOn (fun z => (s z : EReal)) univ ∧
      (∀ x, 0 ≤ s x) ∧
      (∀ x, |(q x).re| < δ → 0 < s x) ∧
      (∀ x, δ ≤ |(q x).re| → s x = 0) ∧
      (∀ x v, 0 ≤ leviValue s x v) := by
  let lbd : ℝ := Real.pi / (2 * δ)
  let H : E → ℂ := fun x => Complex.exp (-(lbd : ℂ) * Complex.I * q x)
  let R : Set E := {x | |(q x).re| < 2 * δ}
  let V : Set E := {x | δ < |(q x).re|}
  let f : E → ℝ := fun x => (H x).re
  let F : E → ℝ := fun x => convexPositive (f x)
  let s : E → ℝ := fun x => if x ∈ R then F x else 0
  have hlbd : 0 < lbd := by dsimp [lbd]; positivity
  have hlbdδ : lbd * δ = Real.pi / 2 := by dsimp [lbd]; field_simp
  have hlbd2δ : lbd * (2 * δ) = Real.pi := by nlinarith [hlbdδ]
  have hqre : Continuous (fun x => (q x).re) := Complex.continuous_re.comp hqs.continuous
  have hR : IsOpen R := isOpen_lt hqre.abs continuous_const
  have hV : IsOpen V := isOpen_lt continuous_const hqre.abs
  have hHd : Differentiable ℂ H := by dsimp [H]; fun_prop
  have hHs : ContDiff ℝ ∞ H := by dsimp [H]; fun_prop
  have hfs : ContDiff ℝ ∞ f := Complex.reCLM.contDiff.comp hHs
  have hFs : ContDiff ℝ ∞ F := convexPositive_smooth.comp hfs
  have hFnonneg (x : E) : 0 ≤ F x := by
    dsimp [F, convexPositive]
    by_cases hx : 0 < f x
    · exact mul_nonneg hx.le (expNegInvGlue.nonneg _)
    · simp [expNegInvGlue.zero_of_nonpos (le_of_not_gt hx)]
  have hflev (x v : E) : leviValue f x v = 0 :=
    levi_real_part hHd (hfs.of_le (by simp)) x v
  have hFlev (x v : E) : 0 ≤ leviValue F x v := by
    change 0 ≤ leviValue (convexPositive ∘ f) x v
    rw [leviValue_comp (hfs.of_le (by simp)).contDiffAt
      (convexPositive_smooth.of_le (by simp)).contDiffAt, hflev, mul_zero, zero_add]
    exact div_nonneg (mul_nonneg (convexPositive_derivs_nonneg _).2
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num)
  have hFpsh : IsPSHOn (fun x => (F x : EReal)) univ :=
    isPSHOn_of_levi (hFs.of_le (by simp)) (fun x _ v => hFlev x v)
  have hsign (x : E) (hlo : δ ≤ |(q x).re|) (hhi : |(q x).re| ≤ 2 * δ) : f x ≤ 0 := by
    have hl : Real.pi / 2 ≤ |lbd * (q x).re| := by
      rw [abs_mul, abs_of_pos hlbd, ← hlbdδ]
      exact mul_le_mul_of_nonneg_left hlo hlbd.le
    have hu : |lbd * (q x).re| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos hlbd, ← hlbd2δ]
      exact mul_le_mul_of_nonneg_left hhi hlbd.le
    dsimp [f, H]
    rw [strip_exp_re]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (strip_cos_nonpos hl hu)
  have hcover : Rᶜ ⊆ V := by
    intro x hx
    change δ < |(q x).re|
    change ¬ |(q x).re| < 2 * δ at hx
    linarith
  have hFzero (x : E) (hx : f x ≤ 0) : F x = 0 := by
    simp [F, convexPositive, expNegInvGlue.zero_of_nonpos hx]
  have hdom : ∀ x ∈ R ∩ V, F x ≤ 0 := by
    intro x hx
    rw [hFzero x (hsign x (le_of_lt hx.2) (le_of_lt hx.1))]
  have hglue := psh_glue_max hR hV hcover hdom
    (hFpsh.mono (subset_univ _)) (isPSHOn_const 0 (by simp) univ)
  have hpsh : IsPSHOn (fun x => (s x : EReal)) univ := by
    apply hglue.congr
    intro x _
    change ((if x ∈ R then max (F x) 0 else 0 : ℝ) : EReal) = (s x : EReal)
    by_cases hx : x ∈ R <;> simp [s, hx, max_eq_left (hFnonneg x)]
  have hzero (x : E) (hx : δ ≤ |(q x).re|) : s x = 0 := by
    by_cases hxr : x ∈ R
    · simp [s, hxr, hFzero x (hsign x hx (le_of_lt hxr))]
    · simp [s, hxr]
  have hsmooth : ContDiff ℝ ∞ s := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxr : x ∈ R
    · apply hFs.contDiffAt.congr_of_eventuallyEq
      filter_upwards [hR.mem_nhds hxr] with y hy
      simp [s, hy]
    · have hxv : x ∈ V := hcover hxr
      apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [hV.mem_nhds hxv] with y hy
      exact hzero y (le_of_lt hy)
  have hslev (x v : E) : 0 ≤ leviValue s x v := by
    by_cases hxr : x ∈ R
    · have he : s =ᶠ[𝓝 x] F := by
        filter_upwards [hR.mem_nhds hxr] with y hy
        simp [s, hy]
      rw [leviValue_congr_nhds he]
      exact hFlev x v
    · have he : s =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hV.mem_nhds (hcover hxr)] with y hy
        exact hzero y (le_of_lt hy)
      rw [leviValue_congr_nhds he, leviValue_const]
  refine ⟨s, hsmooth, hpsh, ?_, ?_, hzero, hslev⟩
  · intro x
    by_cases hx : x ∈ R <;> simp [s, hx, hFnonneg]
  · intro x hx
    have hxr : x ∈ R := by dsimp [R]; linarith
    have hp : 0 < f x := by
      dsimp [f, H]
      rw [strip_exp_re]
      apply mul_pos (Real.exp_pos _)
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> have h := abs_lt.mp hx <;>
        nlinarith [mul_lt_mul_of_pos_left h.1 hlbd, mul_lt_mul_of_pos_left h.2 hlbd]
    simp only [s, hxr, ↓reduceIte, F, convexPositive]
    exact mul_pos hp (expNegInvGlue.pos_of_pos hp)

end OTConverse
