module

public import OTConverse.Separation.OneScale.SmoothRamp
public import KahlerExtension.Foundations.Levi.LeviChain
public import KahlerExtension.Foundations.Plurisubharmonic.LeviPSH

/-!
# Smooth maximum of plurisubharmonic functions

The regularized maximum agrees exactly with either input where its advantage is sufficiently
large. This exact agreement is used to glue smooth functions across an open collar.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff
open KahlerExtension

namespace OTConverse

/-- A smooth replacement for the maximum, agreeing with each entry when they are separated. -/
def smoothMax (f g : ℝ) : ℝ := f + smoothRamp (g + (1 - smoothRamp 1) - f)

/-- The smooth maximum equals the first entry when the second is sufficiently smaller. -/
theorem smoothMax_eq_left {a b : ℝ} (h : b + (1 - smoothRamp 1) ≤ a) :
    smoothMax a b = a := by
  rw [smoothMax, smoothRamp_zero (by linarith), add_zero]

/-- The smooth maximum equals the second entry when it is sufficiently larger. -/
theorem smoothMax_eq_right {a b : ℝ} (h : a + 1 ≤ b + (1 - smoothRamp 1)) :
    smoothMax a b = b := by
  rw [smoothMax, smoothRamp_affine (by linarith)]
  ring

/-- The smooth maximum of smooth functions is smooth. -/
theorem smoothMax_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => smoothMax (f x) (g x)) := by
  change ContDiff ℝ ∞ (fun x => f x + smoothRamp (g x + (1 - smoothRamp 1) - f x))
  exact hf.add (smoothRamp_properties.1.comp ((hg.add contDiff_const).sub hf))

/-- The Levi form of the smooth maximum is nonnegative where both entries have nonnegative
Levi form. -/
theorem smoothMax_levi_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {x : E} (hlf : ∀ v, 0 ≤ leviValue f x v) (hlg : ∀ v, 0 ≤ leviValue g x v)
    (v : E) : 0 ≤ leviValue (fun z => smoothMax (f z) (g z)) x v := by
  let u : E → ℝ := fun z => g z + (1 - smoothRamp 1) - f z
  have hu : ContDiff ℝ 2 u := (hg.add contDiff_const).sub hf
  have hsub : leviValue u x v = leviValue g x v - leviValue f x v := by
    have hc : ContDiff ℝ 2 (fun _ : E => 1 - smoothRamp 1) := contDiff_const
    have h₁ := leviValue_add (p := x) (hg.add hc).contDiffAt hf.neg.contDiffAt v
    have h₂ := leviValue_add (p := x) hg.contDiffAt hc.contDiffAt v
    have h₃ := leviValue_const_mul (p := x) (-1) hf.contDiffAt v
    have hn : (fun z : E => - f z) = (fun z => (-1 : ℝ) * f z) := by ext; ring
    rw [hn, h₃] at h₁
    have hc : leviValue (fun _ : E => 1 - smoothRamp 1) x v = 0 := leviValue_const _ _ _
    rw [hc, add_zero] at h₂
    change leviValue (fun z => g z + (1 - smoothRamp 1) + -f z) x v = _ at h₁
    dsimp [u]
    rw [show (fun z => g z + (1 - smoothRamp 1) - f z) =
      (fun z => g z + (1 - smoothRamp 1) + -f z) by ext; ring, h₁, h₂]
    ring
  have hcomp := leviValue_comp (z := x) hu.contDiffAt
    (smoothRamp_properties.1.of_le (by simp)).contDiffAt v
  have hsum := leviValue_add (p := x) hf.contDiffAt
    ((smoothRamp_properties.1.of_le (by simp)).comp hu).contDiffAt v
  change 0 ≤ leviValue (fun z => f z + smoothRamp (u z)) x v
  change 0 ≤ leviValue (fun z => f z + (smoothRamp ∘ u) z) x v
  rw [hsum]
  rw [hcomp, hsub]
  have hd := smoothRamp_properties.2 (u x)
  have hn : 0 ≤ deriv (deriv smoothRamp) (u x) *
      ((fderiv ℝ u x v) ^ 2 + (fderiv ℝ u x (Complex.I • v)) ^ 2) / 4 := by
    exact div_nonneg (mul_nonneg hd.2.2 (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num)
  nlinarith [mul_nonneg hd.1 (hlg v), mul_nonneg (sub_nonneg.mpr hd.2.1) (hlf v)]

end OTConverse
