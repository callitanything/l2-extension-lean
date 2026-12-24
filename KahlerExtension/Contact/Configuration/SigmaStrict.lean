module

public import KahlerExtension.Contact.Configuration.SigmaLine
public import KahlerExtension.Contact.Configuration.StrictProfile

/-!
# Positivity in the two initial directions

On each line in the contact plane, the quadratic perturbation
and the square give the strict inequality needed in Lemma 5.6.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {x w p : E} {g : ℂ → ℂ} {τ : ℂ} {L : E →L[ℂ] ℂ} {ε M : ℝ}

/-- Let g be entire, u = p - (x + τ w) nonzero, L(w) = 1, L(u) = 0 and ε > 0, and suppose that σ =
`contactSigma` vanishes at `p`. Then σ + σ² has positive Levi form at `p` in every direction a w +
b u with (a, b) ≠ 0. -/
theorem contactSigma_strict (hg : Differentiable ℂ g) (hp : p - (x + τ • w) ≠ 0)
    (hw : L w = 1) (hu : L (p - (x + τ • w)) = 0) (hε : 0 < ε)
    (hz : contactSigma x w p g ε M τ L p = 0) (a b : ℂ) (hne : a ≠ 0 ∨ b ≠ 0) :
    0 < leviValue (fun z => contactSigma x w p g ε M τ L z +
      contactSigma x w p g ε M τ L z ^ 2) p (a • w + b • (p - (x + τ • w))) := by
  let σ := contactSigma x w p g ε M τ L
  let v : E := a • w + b • (p - (x + τ • w))
  have hσ : ContDiffAt ℝ ∞ σ p :=
    (contactSigma_smooth hg hp ε M L).self_of_nhds
  have hσ2 : ContDiffAt ℝ 2 σ p := hσ.of_le (by simp)
  let T : ℂ →L[ℂ] E := ContinuousLinearMap.toSpanSingleton ℂ v
  have hmap : ContDiff ℝ 2 (fun z : ℂ => p + z • v) := by
    simpa [T] using contDiff_const.add (T.restrictScalars ℝ).contDiff
  have hline : ContDiffAt ℝ 2 (fun z : ℂ => σ (p + z • v)) 0 := by
    have hout : ContDiffAt ℝ 2 σ (p + (0 : ℂ) • v) := by simpa using hσ2
    exact hout.comp (0 : ℂ) hmap.contDiffAt
  obtain ⟨h, ha, hd, he⟩ := contactSigma_line hg hp hw hu ε M a b
  have hzero : σ (p + (0 : ℂ) • v) = 0 := by simpa [σ] using hz
  have hstrict := strict_profile hline hzero ha hd he hε hne
  have hidentity := leviValue_line (hσ2.add (hσ2.pow 2)) v
  change 0 < leviValue (fun z => σ z + σ z ^ 2) p v
  rw [← hidentity]
  exact hstrict

end KahlerExtension
