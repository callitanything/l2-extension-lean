module

public import KahlerExtension.Foundations.Plane.Energy
public import KahlerExtension.Foundations.Plane.Hessian
public import KahlerExtension.Foundations.Plane.StokesTerm

/-!
# Symmetric Stokes formula on a complex two-plane

Lemma 6.1 uses two real functions with compact overlap of their
supports inside the domain. Each application has two derivatives.
The identity below is local to their common support.
-/

public section

noncomputable section

open Set MeasureTheory Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {D : Set E} {T : E → E →L[ℂ] E} {f g : E → ℝ}

/-- **Integration by parts** on the frame `a`, `ia`, `b`, `ib` for a closed form with continuously
differentiable coefficients on the open set `D`. The intersection of the supports of f and g is
assumed to be compact and contained in `D`. The integrals of the energy pairing of the derivatives
of f and g and of f times the density `planeLevi` of g exist and have sum zero. -/
theorem plane_integration_by_parts (hD : IsOpen D)
    (hT : ContDiffOn ℝ 1 T D) (hc : IsClassicallyClosed D T)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hk : IsCompact (tsupport f ∩ tsupport g)) (hs : tsupport f ∩ tsupport g ⊆ D)
    (a b : E) :
    let X := fun z => planeEnergy (T z) a b (fderiv ℝ f z) (fderiv ℝ g z)
    let Y := fun z => f z * planeLevi (T z) a b g z
    IntegrableOn X D μ ∧ IntegrableOn Y D μ ∧
      (∫ z in D, X z ∂μ) + (∫ z in D, Y z ∂μ) = 0 := by
  have h1 := cyclic_product_integral (μ := μ) hD hT hc hf hg hk hs a (Complex.I • a) b b
  have h2 := cyclic_product_integral (μ := μ) hD hT hc hf hg hk hs a (Complex.I • a) (Complex.I • b) (Complex.I • b)
  have h3 := cyclic_product_integral (μ := μ) hD hT hc hf hg hk hs b (Complex.I • b) a a
  have h4 := cyclic_product_integral (μ := μ) hD hT hc hf hg hk hs b (Complex.I • b) (Complex.I • a) (Complex.I • a)
  dsimp only at h1 h2 h3 h4
  dsimp only
  simp only [planeEnergy, planeLevi, planeHessian, mul_add]
  refine ⟨(h1.1.add h2.1).add h3.1 |>.add h4.1,
    (h1.2.1.add h2.2.1).add h3.2.1 |>.add h4.2.1, ?_⟩
  have hx4 := integral_add ((h1.1.add h2.1).add h3.1) h4.1
  have hx3 := integral_add (h1.1.add h2.1) h3.1
  have hx2 := integral_add h1.1 h2.1
  have hy4 := integral_add ((h1.2.1.add h2.2.1).add h3.2.1) h4.2.1
  have hy3 := integral_add (h1.2.1.add h2.2.1) h3.2.1
  have hy2 := integral_add h1.2.1 h2.2.1
  simp only [Pi.add_apply] at hx4 hx3 hx2 hy4 hy3 hy2
  rw [hx4, hx3, hx2, hy4, hy3, hy2]
  linarith [h1.2.2, h2.2.2, h3.2.2, h4.2.2]

/-- **Stokes' formula** on the frame `a`, `ia`, `b`, `ib` for a closed form with continuously
differentiable coefficients on the open set `D`. If the intersection of the supports of f and g is
compact and contained in `D`, then the integral of f times the density `planeLevi` of g is unchanged
when f and g are exchanged. Both integrands are integrable. -/
theorem plane_stokes (hD : IsOpen D)
    (hT : ContDiffOn ℝ 1 T D) (hc : IsClassicallyClosed D T)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hk : IsCompact (tsupport f ∩ tsupport g)) (hs : tsupport f ∩ tsupport g ⊆ D)
    (a b : E) :
    let X := fun z => f z * planeLevi (T z) a b g z
    let Y := fun z => g z * planeLevi (T z) a b f z
    IntegrableOn X D μ ∧ IntegrableOn Y D μ ∧
      (∫ z in D, X z ∂μ) = ∫ z in D, Y z ∂μ := by
  have hfg := plane_integration_by_parts (μ := μ) hD hT hc hf hg hk hs a b
  have hgf := plane_integration_by_parts (μ := μ) hD hT hc hg hf
    (by simpa only [inter_comm] using hk) (by simpa only [inter_comm] using hs) a b
  dsimp only at hfg hgf ⊢
  refine ⟨hfg.2.1, hgf.2.1, ?_⟩
  have he : (fun z => planeEnergy (T z) a b (fderiv ℝ g z) (fderiv ℝ f z)) =
      (fun z => planeEnergy (T z) a b (fderiv ℝ f z) (fderiv ℝ g z)) := by
    funext z
    exact planeEnergy_comm _ _ _ _ _
  rw [he] at hgf
  linarith [hfg.2.2, hgf.2.2]

end KahlerExtension
