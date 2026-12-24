module

public import KahlerExtension.Foundations.MongeAmpere.SmoothMA
public import KahlerExtension.Foundations.Plane.Stokes

/-!
# Monge–Ampère integration by parts

Use the plane identity with the closed field of the smooth
potential in Proposition 4.1.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {f u : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Integration by parts for the Monge–Ampère density in a frame a, b. For smooth u and a
compactly supported C² function f, the integral of f times the density of u equals minus the
integral of the pairing `planeEnergy` of df and du for the Levi form of u, and both integrands
are integrable. -/
theorem ma_by_parts (hu : ContDiff ℝ ∞ u)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (a b : E) :
    let X := fun z => -planeEnergy (smoothLeviField u z) a b (fderiv ℝ f z) (fderiv ℝ u z)
    Integrable X μ ∧ Integrable (fun z => f z * planeMongeAmpere u a b z) μ ∧
    (∫ z, f z * planeMongeAmpere u a b z ∂μ) = ∫ z, X z ∂μ := by
  have hr := smoothLeviField_spec hu
  have h := plane_integration_by_parts (μ := μ) isOpen_univ
    (hr.1.of_le (by simp)).contDiffOn hr.2.1 hf
    (hu.of_le (by simp)) (hfc.inter_right (isClosed_tsupport _)) (subset_univ _) a b
  dsimp only at h ⊢
  simp only [integrableOn_univ, setIntegral_univ] at h
  refine ⟨h.1.neg, h.2.1, ?_⟩
  rw [integral_neg]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h.2.2)

end KahlerExtension
