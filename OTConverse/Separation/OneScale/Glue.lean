module

public import KahlerExtension.Foundations.Plurisubharmonic.Local
public import KahlerExtension.Foundations.Plurisubharmonic.TruncateWeight

/-! # Gluing a local maximum -/

public section

noncomputable section

open Set
open scoped Classical
open KahlerExtension

namespace OTConverse

/-- A local plurisubharmonic function can be glued to a global one by taking the maximum,
provided the global function dominates near the boundary of the local domain. -/
theorem psh_glue_max {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R V : Set E} {f g : E → ℝ} (hR : IsOpen R) (hV : IsOpen V)
    (hcover : Rᶜ ⊆ V) (hdom : ∀ x ∈ R ∩ V, f x ≤ g x)
    (hf : IsPSHOn (fun x => (f x : EReal)) R)
    (hg : IsPSHOn (fun x => (g x : EReal)) univ) :
    IsPSHOn (fun x => ((if x ∈ R then max (f x) (g x) else g x : ℝ) : EReal)) univ := by
  classical
  let b : E → ℝ := fun x => if x ∈ R then max (f x) (g x) else g x
  have hbR (x : E) (hx : x ∈ R) : b x = max (f x) (g x) := by simp [b, hx]
  have hbV (x : E) (hx : x ∈ V) : b x = g x := by
    by_cases hxr : x ∈ R
    · simp [b, hxr, max_eq_right (hdom x ⟨hxr, hx⟩)]
    · simp [b, hxr]
  change IsPSHOn (fun x => (b x : EReal)) univ
  apply IsPSHOn.of_local isOpen_univ
  intro x _
  by_cases hx : x ∈ R
  · refine ⟨R, hR, hx, ?_⟩
    apply (hf.sup (hg.mono (subset_univ _))).congr
    intro y hy
    change max (f y : EReal) (g y : EReal) = (b y : EReal)
    rw [hbR y hy]
    by_cases hh : f y ≤ g y
    · simp [max_eq_right hh, EReal.coe_le_coe_iff.mpr hh]
    · have hh' : g y ≤ f y := le_of_not_ge hh
      simp [max_eq_left hh', EReal.coe_le_coe_iff.mpr hh']
  · refine ⟨V, hV, hcover hx, ?_⟩
    apply (hg.mono (subset_univ _)).congr
    intro y hy
    exact congrArg (fun t : ℝ => (t : EReal)) (hbV y hy).symm

end OTConverse
