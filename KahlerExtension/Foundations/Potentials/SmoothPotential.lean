module

public import KahlerExtension.Foundations.Current.ClassicalForm
public import KahlerExtension.Foundations.Current.RealIdentities
public import KahlerExtension.Foundations.Levi.Levi
public import KahlerExtension.Foundations.Weak.BarTransport
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviProblem

/-!
# Smooth local potentials of closed Hermitian forms

On a convex open set $U$ a smooth closed form $\operatorname{Re}\langle v, A(z)v\rangle$
is the Levi form of a smooth function. The radial homotopy gives a real one-form $\sigma$ with
$d\sigma(v,w)=$ `realTwoForm (A z) v w`. The $\bar\partial$ theorem of the vendored
PaperLib solves `barD ν z v = σ z v + I * σ z (I • v)`, where `barD` is twice
the usual antiholomorphic derivative. Its real part reads
$\sigma=d\operatorname{Re}\nu-\tfrac12\,dh\circ I$ with $h=2\operatorname{Im}\nu$,
and evaluating $d\sigma$ on $(v,Iv)$ gives twice the Levi form of $h$.
-/

public section

noncomputable section

open Set MeasureTheory Topology
open scoped ContDiff ComplexConjugate

namespace KahlerExtension

section Poincare

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Derivative of a bilinear field evaluated on constant directions. -/
theorem hasFDerivAt_bilinear_apply {B : V → V →L[ℝ] V →L[ℝ] ℝ} {x : V}
    (hB : DifferentiableAt ℝ B x) (w t : V) :
    HasFDerivAt (fun z => B z w t) (((fderiv ℝ B x).flip w).flip t) x := by
  have h1 : HasFDerivAt (fun z => B z w) ((fderiv ℝ B x).flip w) x := by
    simpa using hB.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  simpa using h1.clm_apply (hasFDerivAt_const t x)

/-- Constant directions pass through the derivative of a bilinear field. -/
theorem fderiv_bilinear_apply {B : V → V →L[ℝ] V →L[ℝ] ℝ} {x : V}
    (hB : DifferentiableAt ℝ B x) (v w t : V) :
    fderiv ℝ (fun z => B z w t) x v = fderiv ℝ B x v w t := by
  rw [(hasFDerivAt_bilinear_apply hB w t).fderiv]
  rfl

/-- Evaluation commutes with the integral of a continuous operator field. -/
theorem intervalIntegral_clm_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {D : ℝ → V →L[ℝ] W} (hD : ContinuousOn D (uIcc 0 1)) (a : V) :
    (∫ t in (0 : ℝ)..1, D t) a = ∫ t in (0 : ℝ)..1, D t a :=
  ContinuousLinearMap.intervalIntegral_apply hD.intervalIntegrable a

-- Two single evaluations avoid the failing instance search on `V →L[ℝ] V →L[ℝ] ℝ`.
/-- Evaluation on two vectors commutes with the integral over `[0, 1]` of a continuous field of
bilinear forms. -/
theorem intervalIntegral_bilinear_apply {D : ℝ → V →L[ℝ] V →L[ℝ] ℝ}
    (hD : ContinuousOn D (uIcc 0 1)) (a b : V) :
    (∫ t in (0 : ℝ)..1, D t) a b = ∫ t in (0 : ℝ)..1, D t a b := by
  rw [intervalIntegral_clm_apply hD,
    intervalIntegral_clm_apply (hD.clm_apply continuousOn_const)]

/-- The radial average `∫₀¹ t B(x₀ + t (z - x₀)) (z - x₀) dt` is smooth, and its derivative
is computed under the integral sign. -/
theorem radial_average {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set V} {B : V → V →L[ℝ] W} {x₀ : V} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (fun z => ∫ t in (0 : ℝ)..1, t • B (x₀ + t • (z - x₀)) (z - x₀)) U ∧
    ∀ z ∈ U,
      ContinuousOn (fun t : ℝ => t • (B (x₀ + t • (z - x₀)) +
        t • (fderiv ℝ B (x₀ + t • (z - x₀))).flip (z - x₀))) (uIcc 0 1) ∧
      fderiv ℝ (fun z => ∫ t in (0 : ℝ)..1, t • B (x₀ + t • (z - x₀)) (z - x₀)) z =
        ∫ t in (0 : ℝ)..1, t • (B (x₀ + t • (z - x₀)) +
          t • (fderiv ℝ B (x₀ + t • (z - x₀))).flip (z - x₀)) := by
  have hseg : ∀ z ∈ U, ∀ t ∈ uIcc (0 : ℝ) 1, x₀ + t • (z - x₀) ∈ U := by
    intro z hz t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact hconv.add_smul_sub_mem hx₀ hz ht
  let f : V → ℝ → W := fun z t => t • B (x₀ + t • (z - x₀)) (z - x₀)
  have hf : ContDiffOn ℝ ∞ f.uncurry (U ×ˢ uIcc (0 : ℝ) 1) := by
    have hγ : ContDiff ℝ ∞ (fun p : V × ℝ => x₀ + p.2 • (p.1 - x₀)) := by fun_prop
    have h1 : ContDiffOn ℝ ∞ (fun p : V × ℝ => B (x₀ + p.2 • (p.1 - x₀)))
        (U ×ˢ uIcc (0 : ℝ) 1) :=
      hB.comp hγ.contDiffOn (fun p hp => hseg p.1 hp.1 p.2 hp.2)
    exact contDiff_snd.contDiffOn.smul
      (h1.clm_apply (contDiff_fst.sub contDiff_const).contDiffOn)
  refine ⟨hf.parametric_intervalIntegral hU, fun z hz => ⟨?_, ?_⟩⟩
  · have hγc : Continuous (fun t : ℝ => x₀ + t • (z - x₀)) := by fun_prop
    have hBc : ContinuousOn (fun t : ℝ => B (x₀ + t • (z - x₀))) (uIcc (0 : ℝ) 1) :=
      hB.continuousOn.comp hγc.continuousOn (fun t ht => hseg z hz t ht)
    have hdBc : ContinuousOn (fun t : ℝ => fderiv ℝ B (x₀ + t • (z - x₀))) (uIcc (0 : ℝ) 1) :=
      (hB.continuousOn_fderiv_of_isOpen hU (by simp)).comp hγc.continuousOn
        (fun t ht => hseg z hz t ht)
    have hflip : ContinuousOn
        (fun t : ℝ => (fderiv ℝ B (x₀ + t • (z - x₀))).flip (z - x₀)) (uIcc (0 : ℝ) 1) :=
      ((ContinuousLinearMap.flipₗᵢ ℝ V V W).continuous.comp_continuousOn hdBc).clm_apply
        continuousOn_const
    exact continuousOn_id.smul (hBc.add (continuousOn_id.smul hflip))
  · refine (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (f := f) (hU.mem_nhds hz)
      (hf.of_le (by simp))).fderiv.trans (intervalIntegral.integral_congr ?_)
    intro t ht
    have hg : HasFDerivAt (fun x : V => x₀ + t • (x - x₀)) (t • ContinuousLinearMap.id ℝ V) z :=
      (((hasFDerivAt_id z).sub_const x₀).const_smul t).const_add x₀
    have hd : DifferentiableAt ℝ B (x₀ + t • (z - x₀)) :=
      (hB.contDiffAt (hU.mem_nhds (hseg z hz t ht))).differentiableAt (by simp)
    have h1 := (hd.hasFDerivAt.comp z hg).clm_apply ((hasFDerivAt_id z).sub_const x₀)
    refine Eq.trans (h1.const_smul t).fderiv ?_
    ext a
    simp

/-- Poincaré lemma for smooth closed real two-forms on a convex open set. -/
theorem exists_smooth_primitive_twoForm {U : Set V} {B : V → V →L[ℝ] V →L[ℝ] ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hB : ContDiffOn ℝ ∞ B U)
    (halt : ∀ z v w, B z w v = -B z v w)
    (hcl : ∀ x ∈ U, ∀ v w t, fderiv ℝ (fun z => B z w t) x v +
      fderiv ℝ (fun z => B z t v) x w + fderiv ℝ (fun z => B z v w) x t = 0) :
    ∃ σ : V → V →L[ℝ] ℝ, ContDiffOn ℝ ∞ σ U ∧
      ∀ z ∈ U, ∀ v w, fderiv ℝ σ z v w - fderiv ℝ σ z w v = B z v w := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, contDiffOn_empty, by simp⟩
  obtain ⟨hσ, hdσ⟩ := radial_average hU hconv hx₀ hB
  refine ⟨_, hσ, ?_⟩
  intro z hz v w
  obtain ⟨hDc, hder⟩ := hdσ z hz
  rw [hder]
  let u : V := z - x₀
  let γ : ℝ → V := fun t => x₀ + t • u
  let D : ℝ → V →L[ℝ] V →L[ℝ] ℝ := fun t =>
    t • (B (γ t) + t • (fderiv ℝ B (γ t)).flip u)
  change ContinuousOn D _ at hDc
  change (∫ t in (0 : ℝ)..1, D t) v w - (∫ t in (0 : ℝ)..1, D t) w v = _
  have hev (a b : V) : (∫ t in (0 : ℝ)..1, D t) a b = ∫ t in (0 : ℝ)..1, D t a b :=
    intervalIntegral_bilinear_apply hDc a b
  have hci (a b : V) : IntervalIntegrable (fun t => D t a b) volume 0 1 :=
    ((hDc.clm_apply continuousOn_const).clm_apply continuousOn_const).intervalIntegrable
  rw [hev, hev, ← intervalIntegral.integral_sub (hci v w) (hci w v)]
  have hprim : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => s ^ 2 * B (γ s) v w) (D t v w - D t w v) t := by
    intro t ht
    have hx : γ t ∈ U := by
      rw [uIcc_of_le zero_le_one] at ht
      exact hconv.add_smul_sub_mem hx₀ hz ht
    have hd : DifferentiableAt ℝ B (γ t) :=
      (hB.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hγ' : HasDerivAt γ u t :=
      (((hasDerivAt_id t).smul_const u).const_add x₀).congr_deriv (one_smul ℝ u)
    have h2 : HasDerivAt (fun s => B (γ s) v w) (fderiv ℝ B (γ t) u v w) t :=
      (hasFDerivAt_bilinear_apply hd v w).comp_hasDerivAt t hγ'
    refine ((hasDerivAt_pow 2 t).mul h2).congr_deriv ?_
    have hc := hcl _ hx v w u
    rw [fderiv_bilinear_apply hd, fderiv_bilinear_apply hd, fderiv_bilinear_apply hd] at hc
    have ha : fderiv ℝ B (γ t) v w u = -fderiv ℝ B (γ t) v u w := by
      rw [← fderiv_bilinear_apply hd, ← fderiv_bilinear_apply hd,
        show (fun z => B z w u) = fun z => -B z u w from funext fun z => halt z u w]
      simp [fderiv_fun_neg]
    have hb := halt (γ t) v w
    simp only [D, smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    push_cast
    rw [hb]
    linear_combination t ^ 2 * hc - t ^ 2 * ha
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim ((hci v w).sub (hci w v))]
  simp [γ, u]

end Poincare

section Bilinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The real coefficients of a smooth operator field are smooth. -/
theorem realTwoForm_contDiffOn_infty {D : Set E} {A : E → E →L[ℂ] E}
    (hA : ContDiffOn ℝ ∞ A D) (v w : E) :
    ContDiffOn ℝ ∞ (fun z => realTwoForm (A z) v w) D := by
  have hreal : ContDiffOn ℝ ∞ (fun z => (A z).restrictScalars ℝ) D :=
    (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).contDiff.comp_contDiffOn hA
  have h (v : E) : ContDiffOn ℝ ∞ (fun z => A z v) D := hreal.clm_apply contDiffOn_const
  exact (Complex.imCLM.contDiff.comp_contDiffOn (contDiffOn_const.inner ℂ (h w))).sub
    (Complex.imCLM.contDiff.comp_contDiffOn (contDiffOn_const.inner ℂ (h v)))

variable [FiniteDimensional ℂ E]

/-- The real alternating form of `T` as a continuous bilinear map. -/
theorem exists_realTwoForm_bilinear (T : E →L[ℂ] E) :
    ∃ B : E →L[ℝ] E →L[ℝ] ℝ, ∀ v w, B v w = realTwoForm T v w := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  let b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (realTwoForm T)
    (realTwoForm_add_left T) (realTwoForm_smul_left T)
    (fun a b c => by
      rw [realTwoForm_swap T (b + c), realTwoForm_add_left, realTwoForm_swap T a b,
        realTwoForm_swap T a c]; ring)
    (fun r a b => by
      rw [realTwoForm_swap T (r • b), realTwoForm_smul_left, realTwoForm_swap T a b,
        smul_eq_mul]; ring)
  exact ⟨LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap ∘ₗ b),
    fun v w => rfl⟩

end Bilinear

section Dbar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable [FiniteDimensional ℂ E]

/-- If `dσ` has type `(1,1)`, its antiholomorphic part `v ↦ σ v + I * σ (I • v)` is
`barD ν` for a smooth `ν` on a convex open set. -/
theorem exists_smooth_barD_eq {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    {σ : E → E →L[ℝ] ℝ} (hσ : ContDiffOn ℝ ∞ σ U)
    (htype : ∀ z ∈ U, ∀ v w,
      fderiv ℝ σ z (Complex.I • v) (Complex.I • w) - fderiv ℝ σ z (Complex.I • w) (Complex.I • v) =
        fderiv ℝ σ z v w - fderiv ℝ σ z w v) :
    ∃ ν : E → ℂ, ContDiffOn ℝ ∞ ν U ∧
      ∀ z ∈ U, ∀ v, barD ν z v = σ z v + Complex.I * σ z (Complex.I • v) := by
  classical
  let ι := Fin (Module.finrank ℂ E)
  let L : (ι → ℂ) ≃L[ℂ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [ι])
  let Ω : Set (ι → ℂ) := L ⁻¹' U
  have hΩ : IsOpen Ω := hU.preimage L.continuous
  have hΩc : Convex ℝ Ω := hconv.linear_preimage ((L : (ι → ℂ) →ₗ[ℂ] E).restrictScalars ℝ)
  -- the coefficient of the (0,1) part in a fixed direction
  let c : E → E → ℂ := fun w z => ((σ z w : ℂ) + Complex.I * (σ z (Complex.I • w) : ℂ)) / 2
  have hreal (w : E) : ContDiffOn ℝ ∞ (fun z => (σ z w : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hσ.clm_apply contDiffOn_const)
  have hc (w : E) : ContDiffOn ℝ ∞ (c w) U :=
    ((hreal w).add (contDiffOn_const.mul (hreal _))).div_const 2
  have hcd (w z : E) (hz : z ∈ U) (v : E) : fderiv ℝ (c w) z v =
      ((fderiv ℝ σ z v w : ℂ) + Complex.I * (fderiv ℝ σ z v (Complex.I • w) : ℂ)) / 2 := by
    have hd : HasFDerivAt σ (fderiv ℝ σ z) z :=
      ((hσ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have h1 (w : E) : HasFDerivAt (fun z => (σ z w : ℂ))
        (Complex.ofRealCLM.comp ((fderiv ℝ σ z).flip w)) z := by
      have := hd.clm_apply (hasFDerivAt_const w z)
      exact Complex.ofRealCLM.hasFDerivAt.comp z (by simpa using this)
    have h2 := ((h1 w).add ((h1 (Complex.I • w)).const_mul Complex.I)).mul_const (2 : ℂ)⁻¹
    have h3 : HasFDerivAt (c w) _ z := h2
    rw [h3.fderiv]
    simp
    ring
  have hf_sm (j : ι) : ContDiffOn ℝ ∞ (fun ξ => c (L (Pi.single j 1)) (L ξ)) Ω :=
    (hc _).comp (L.contDiff.restrict_scalars ℝ).contDiffOn (fun ξ hξ => hξ)
  have hclosed : Complex.IsDelBarClosedOn (fun j ξ => c (L (Pi.single j 1)) (L ξ)) Ω := by
    intro ξ hξ i j
    have hdc (w : E) : DifferentiableAt ℝ (c w) (L ξ) :=
      ((hc w).contDiffAt (hU.mem_nhds hξ)).differentiableAt (by simp)
    rw [conjWirtingerDeriv_eq_half_barD, conjWirtingerDeriv_eq_half_barD]
    have e1 := barD_comp_clm (L : (ι → ℂ) →L[ℂ] E) ξ (Pi.single i 1)
      (hdc (L (Pi.single j 1)))
    have e2 := barD_comp_clm (L : (ι → ℂ) →L[ℂ] E) ξ (Pi.single j 1)
      (hdc (L (Pi.single i 1)))
    simp only [ContinuousLinearEquiv.coe_coe] at e1 e2
    rw [e1, e2]
    generalize L (Pi.single i 1) = v
    generalize L (Pi.single j 1) = w
    unfold barD
    rw [hcd _ _ hξ, hcd _ _ hξ, hcd _ _ hξ, hcd _ _ hξ]
    have t1 := htype _ hξ v w
    have t2 := htype _ hξ v (Complex.I • w)
    simp only [smul_smul, Complex.I_mul_I, neg_smul, one_smul, map_neg,
      neg_apply] at t2
    apply Complex.ext
    · simp
      linarith
    · simp
      linarith
  obtain ⟨g, hg, hgd⟩ :=
    Complex.exists_contDiffOn_conjWirtingerDeriv_eq_of_hasSmoothStrictlyPshExhaustion
      (Complex.hasSmoothStrictlyPshExhaustion_of_isOpen_of_convex hΩ hΩc) hf_sm hclosed
  have hmem : ∀ z ∈ U, L.symm z ∈ Ω := fun z hz => by simpa [Ω] using hz
  refine ⟨fun z => g (L.symm z),
    hg.comp (L.symm.contDiff.restrict_scalars ℝ).contDiffOn hmem, ?_⟩
  intro z hz v
  have hgz : DifferentiableAt ℝ g (L.symm z) :=
    (hg.contDiffAt (hΩ.mem_nhds (hmem z hz))).differentiableAt (by simp)
  have e := barD_comp_clm (L.symm : E →L[ℂ] (ι → ℂ)) z v hgz
  simp only [ContinuousLinearEquiv.coe_coe] at e
  rw [e]
  let Ψ : (ι → ℂ) →L[ℝ] ℂ :=
    (Complex.ofRealCLM.comp (σ z)).comp ((L : (ι → ℂ) →L[ℂ] E).restrictScalars ℝ)
  have hΨ (ζ : ι → ℂ) : Ψ.complexAntilinearPart ζ = c (L ζ) z := by
    rw [ContinuousLinearMap.complexAntilinearPart_apply]
    simp [Ψ, c]
    ring
  have hext : TauCeti.conjWirtingerDeriv g (L.symm z) = Ψ.complexAntilinearPart := by
    apply conjLinear_ext_pi
    intro j
    rw [hgd _ (hmem z hz) j, hΨ]
    simp
  have h := congrArg (fun S : (ι → ℂ) →L⋆[ℂ] ℂ => S (L.symm v)) hext
  simp only [hΨ, conjWirtingerDeriv_eq_half_barD, ContinuousLinearEquiv.apply_symm_apply] at h
  simp only [c] at h
  linear_combination 2 * h

end Dbar

/-- A smooth closed Hermitian form on a convex open set has a smooth potential. -/
theorem exists_smooth_levi_potential {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} {A : E → E →L[ℂ] E}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hA : ContDiffOn ℝ ∞ A U)
    (hclosed : IsClassicallyClosed U A) :
    ∃ h : E → ℝ, ContDiffOn ℝ ∞ h U ∧ ∀ z ∈ U, ∀ v, leviValue h z v = formValue (A z) v := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  choose B hBv using fun z => exists_realTwoForm_bilinear (A z)
  have hB : ContDiffOn ℝ ∞ B U := by
    refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
    simpa only [hBv] using realTwoForm_contDiffOn_infty hA v w
  obtain ⟨σ, hσ, hdσ⟩ := exists_smooth_primitive_twoForm hU hconv hB
    (fun z v w => by simp only [hBv]; exact realTwoForm_swap _ _ _)
    (fun x hx v w t => by simpa only [hBv] using hclosed x hx v w t)
  obtain ⟨ν, hν, hνσ⟩ := exists_smooth_barD_eq hU hconv hσ (fun z hz v w => by
    rw [hdσ z hz, hdσ z hz, hBv, hBv, realTwoForm_jj])
  have hre : ContDiffOn ℝ ∞ (fun z => (ν z).re) U := Complex.reCLM.contDiff.comp_contDiffOn hν
  have him : ContDiffOn ℝ ∞ (fun z => (ν z).im) U := Complex.imCLM.contDiff.comp_contDiffOn hν
  let a : E → ℝ := fun z => (ν z).re
  let h : E → ℝ := fun z => 2 * (ν z).im
  have hh : ContDiffOn ℝ ∞ h U := contDiffOn_const.mul him
  refine ⟨h, hh, ?_⟩
  intro z hz v₀
  -- the real part of the equation: `σ = da - (dh ∘ I) / 2`
  have hfirst : ∀ y ∈ U, ∀ w, σ y w = fderiv ℝ a y w - fderiv ℝ h y (Complex.I • w) / 2 := by
    intro y hy w
    have hd : HasFDerivAt ν (fderiv ℝ ν y) y :=
      ((hν.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have ha : HasFDerivAt a (Complex.reCLM.comp (fderiv ℝ ν y)) y :=
      Complex.reCLM.hasFDerivAt.comp y hd
    have hi : HasFDerivAt h ((2 : ℝ) • Complex.imCLM.comp (fderiv ℝ ν y)) y :=
      (Complex.imCLM.hasFDerivAt.comp y hd).const_mul 2
    have e := congrArg Complex.re (hνσ y hy w)
    rw [ha.fderiv, hi.fderiv]
    simp [barD] at e ⊢
    linarith
  -- differentiate once more
  have hd2 {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_of_isOpen (m := 1) hU (by simp)).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  have hsecond (v w : E) : fderiv ℝ σ z v w = fderiv ℝ (fderiv ℝ a) z v w -
      fderiv ℝ (fderiv ℝ h) z v (Complex.I • w) / 2 := by
    have hs : DifferentiableAt ℝ σ z :=
      (hσ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have ev {F : E → E →L[ℝ] ℝ} (hF : DifferentiableAt ℝ F z) (w : E) :
        HasFDerivAt (fun y => F y w) ((fderiv ℝ F z).flip w) z := by
      simpa using hF.hasFDerivAt.clm_apply (hasFDerivAt_const w z)
    have h1 := (ev (hd2 hre) w).sub ((ev (hd2 hh) (Complex.I • w)).mul_const (2 : ℝ)⁻¹)
    have h2 := h1.congr_of_eventuallyEq (f₁ := fun y => σ y w)
      (Filter.eventually_of_mem (hU.mem_nhds hz) fun y hy => by
        simp [hfirst y hy w, a, div_eq_mul_inv])
    have h3 := congrArg (fun T : E →L[ℝ] ℝ => T v) ((ev hs w).unique h2)
    simp at h3
    rw [h3]
    simp only [a]
    ring
  have hsymm : fderiv ℝ (fderiv ℝ a) z v₀ (Complex.I • v₀) =
      fderiv ℝ (fderiv ℝ a) z (Complex.I • v₀) v₀ :=
    ((hre.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt (by simp)) _ _
  have key := hdσ z hz v₀ (Complex.I • v₀)
  rw [hBv, realTwoForm_j, hsecond, hsecond, hsymm] at key
  simp only [smul_smul, Complex.I_mul_I, neg_smul, one_smul, map_neg] at key
  unfold leviValue secondReal
  linarith

end KahlerExtension
