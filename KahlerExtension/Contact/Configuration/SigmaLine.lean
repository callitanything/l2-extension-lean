module

public import KahlerExtension.Contact.Configuration.SigmaBase
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The defining function on a complex line

In Lemma 5.6, restrict to a line of the two-plane spanned by
the affine disc and the transverse displacement. Only a local
branch of the logarithm near one is required.
-/

public section

noncomputable section

open Set Filter Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {x w p : E} {g : ℂ → ℂ} {τ : ℂ} {L : E →L[ℂ] ℂ}

/-- Let g be entire, let u = p - (x + τ w) be nonzero, and let L be a linear form with L(w) = 1
and L(u) = 0. On the complex line z ↦ p + z (a w + b u) the function `contactSigma` equals
Re h(z) + ε |τ + z a|² for z near 0, with h analytic at 0. If a = 0, then h has the derivative
-b at 0. -/
theorem contactSigma_line (hg : Differentiable ℂ g) (hp : p - (x + τ • w) ≠ 0)
    (hw : L w = 1) (hu : L (p - (x + τ • w)) = 0) (ε M : ℝ) (a b : ℂ) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ (a = 0 → HasDerivAt h (-b) 0) ∧
      (fun z : ℂ => contactSigma x w p g ε M τ L (p + z • (a • w + b • (p - (x + τ • w)))))
        =ᶠ[𝓝 0] (fun z => (h z).re + ε * ‖τ + z * a‖ ^ 2) := by
  let u : E := p - (x + τ • w)
  let h : ℂ → ℂ := fun z => -Complex.log (1 + z * b) - (Real.log ‖u‖ : ℂ) - g (τ + z * a) - M
  have hone : AnalyticAt ℂ Complex.log 1 := by
    apply DifferentiableOn.analyticAt (s := Complex.slitPlane)
    · intro z hz
      exact (Complex.differentiableAt_log hz).differentiableWithinAt
    · exact Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
  have hlin : AnalyticAt ℂ (fun z : ℂ => 1 + z * b) 0 :=
    analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have hlog : AnalyticAt ℂ (fun z : ℂ => Complex.log (1 + z * b)) 0 := by
    have hone' : AnalyticAt ℂ Complex.log ((fun z : ℂ => 1 + z * b) 0) := by
      simpa using hone
    exact AnalyticAt.comp (f := fun z : ℂ => 1 + z * b) (x := (0 : ℂ)) hone' hlin
  have hga : AnalyticAt ℂ (fun z : ℂ => g (τ + z * a)) 0 := by
    have hg' : AnalyticAt ℂ g ((fun z : ℂ => τ + z * a) 0) := by
      simpa using hg.analyticAt τ
    exact AnalyticAt.comp (f := fun z : ℂ => τ + z * a) (x := (0 : ℂ)) hg'
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
  refine ⟨h, (((hlog.neg.sub analyticAt_const).sub hga).sub analyticAt_const), ?_, ?_⟩
  · intro ha
    subst a
    have hder : HasDerivAt (fun z : ℂ => Complex.log (1 + z * b)) b 0 := by
      have hi : HasDerivAt (fun z : ℂ => 1 + z * b) b 0 := by
        convert ((hasDerivAt_id (0 : ℂ) |>.mul_const b).const_add (1 : ℂ)) using 1 <;> simp
      have hh := hi.clog (by simp [Complex.one_mem_slitPlane])
      simpa using hh
    dsimp [h]
    simpa using (((hder.neg.sub_const (Real.log ‖u‖ : ℂ)).sub_const (g τ)).sub_const (M : ℂ))
  · have hnear : ∀ᶠ z : ℂ in 𝓝 0, 1 + z * b ≠ 0 := by
      have hc : Continuous (fun z : ℂ => 1 + z * b) := by fun_prop
      have hh := hc.continuousAt.eventually_ne (by simp : (1 : ℂ) + 0 * b ≠ 0)
      exact hh
    filter_upwards [hnear] with z hz
    have hs : τ + L ((p + z • (a • w + b • u)) - p) = τ + z * a := by
      simp [map_add, map_smul, hw, hu, u, smul_smul]
    have hq : (p + z • (a • w + b • u)) - (x + (τ + z * a) • w) = (1 + z * b) • u := by
      dsimp [u]
      simp only [smul_add, smul_smul, add_smul, one_smul]
      module
    have hnorm : ‖(p + z • (a • w + b • u)) - (x + (τ + z * a) • w)‖ =
        ‖1 + z * b‖ * ‖u‖ := by rw [hq, norm_smul]
    change -Real.log ‖p + z • (a • w + b • u) -
        (x + (τ + L ((p + z • (a • w + b • u)) - p)) • w)‖ -
        (g (τ + L ((p + z • (a • w + b • u)) - p))).re +
        ε * ‖τ + L ((p + z • (a • w + b • u)) - p)‖ ^ 2 - M = _
    rw [hs, hnorm]
    simp only [h, Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.log_re]
    rw [Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hp)]
    ring

end KahlerExtension
