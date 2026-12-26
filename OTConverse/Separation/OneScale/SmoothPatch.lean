module

public import OTConverse.Separation.OneScale.SmoothMax
public import KahlerExtension.Foundations.Potentials.Pluriharmonic

/-! # Smooth patching by a regularized maximum -/

public section

noncomputable section

open Set Filter Topology
open scoped Classical ContDiff
open KahlerExtension

namespace OTConverse

/-- A smooth local function with nonnegative Levi form can be glued to a smooth global one
by a smooth maximum if the global function dominates on an open collar of the boundary. -/
theorem exists_smooth_psh_patch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {R V : Set E} {f g : E → ℝ} (hR : IsOpen R) (hV : IsOpen V)
    (hcover : Rᶜ ⊆ V) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hdom : ∀ x ∈ R ∩ V, f x + 1 ≤ g x + (1 - smoothRamp 1))
    (hlf : ∀ x ∈ R, ∀ v, 0 ≤ leviValue f x v)
    (hlg : ∀ x v, 0 ≤ leviValue g x v) :
    ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧ (∀ x v, 0 ≤ leviValue b x v) ∧
      (∀ x ∈ R, b x = smoothMax (f x) (g x)) ∧
      (∀ x ∈ Rᶜ, b x = g x) ∧
      (∀ x ∈ R, g x + (1 - smoothRamp 1) ≤ f x → b x = f x) := by
  let b : E → ℝ := fun x => if x ∈ R then smoothMax (f x) (g x) else g x
  have hbin (x : E) (hx : x ∈ R) : b x = smoothMax (f x) (g x) := by simp [b, hx]
  have hbout (x : E) (hx : x ∈ V) : b x = g x := by
    by_cases hr : x ∈ R
    · simp [b, hr, smoothMax_eq_right (hdom x ⟨hr, hx⟩)]
    · simp [b, hr]
  have hsm : ContDiff ℝ ∞ b := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ R
    · apply (smoothMax_contDiff hf hg).contDiffAt.congr_of_eventuallyEq
      filter_upwards [hR.mem_nhds hx] with y hy
      exact hbin y hy
    · apply hg.contDiffAt.congr_of_eventuallyEq
      filter_upwards [hV.mem_nhds (hcover hx)] with y hy
      exact hbout y hy
  refine ⟨b, hsm, ?_, hbin, ?_, ?_⟩
  · intro x v
    by_cases hx : x ∈ R
    · have he : b =ᶠ[𝓝 x] fun z => smoothMax (f z) (g z) := by
        filter_upwards [hR.mem_nhds hx] with y hy
        exact hbin y hy
      rw [leviValue_congr_nhds he]
      exact smoothMax_levi_nonneg (hf.of_le (by simp)) (hg.of_le (by simp)) (hlf x hx) (hlg x) v
    · have he : b =ᶠ[𝓝 x] g := by
        filter_upwards [hV.mem_nhds (hcover hx)] with y hy
        exact hbout y hy
      rw [leviValue_congr_nhds he]
      exact hlg x v
  · intro x hx
    exact hbout x (hcover hx)
  · intro x hx he
    rw [hbin x hx, smoothMax_eq_left he]

end OTConverse
