module

public import KahlerExtension.Extension.SectionTrace.UniformMass
public import KahlerExtension.Extension.SectionTrace.LimitTrace
public import KahlerExtension.Extension.SectionTrace.TraceBump

/-!
# Finite mass in coordinates centered inside the domain

The smoothed coefficients have a common weighted bound. At each
point of the open part of the section the original coefficients are
continuous. This suffices for the limiting argument in Lemma 7.1.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {x : E} {A : E → E →L[ℂ] E}
  {D U : Set E} {r R : ℝ} [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [ν.IsAddHaarMeasure]
  {m : ℕ}

/-- Let the form be continuous and nonnegative on the open set `D`, with coefficients integrable
on `U ∩ D` and with the extension by zero closed on the open set `U`. If the closed balls about x
of radius 6 R and 3 r lie in `U` and in `D`, where 0 < r ≤ R, then on every linear section through
x the sum of the diagonal coefficients in an orthonormal basis of the section has finite integral
over the part in `D` of the ball of radius 2 R. -/
theorem anchor_trace (hD : IsOpen D) (hU : IsOpen U) (hA : ContinuousOn A D)
    (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v)
    (hi : ∀ a b : E, IntegrableOn (fun z => realTwoForm (A z) a b) (U ∩ D) μ)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
       ∀ a b c, exteriorTest μ D A f a b c = 0)
    (hr : 0 < r) (hrR : r ≤ R)
    (hx : closedBall x (6 * R) ⊆ U) (hxD : closedBall x (3 * r) ⊆ D)
    (ν : Measure S) [ν.IsAddHaarMeasure] (L : S →ₗᵢ[ℂ] E)
    (b : OrthonormalBasis (Fin m) ℂ S) :
    (∫⁻ z in ball (0 : S) (2 * R) ∩ (sectionMap x L ⁻¹' D),
      ENNReal.ofReal (∑ j, formValue (A (x + L z)) (L (b j))) ∂ν) < ⊤ := by
  have hR : 0 < R := hr.trans_le hrR
  obtain ⟨θ, c, hcpos, hθ, hc, ht, hθ0, hθpos, hs⟩ :=
    exists_trace_bump b hr (R := 4 * R) (by positivity)
  obtain ⟨ρ, K, hρ, hK⟩ := kernel_family μ hr
  obtain ⟨C, hC⟩ := uniform_slice_mass hD hU hA hp hi h hr hrR hx hxD ν L b hθ hc ht hθ0 hs
  let Z : Set S := ball (0 : S) (2 * R) ∩ (sectionMap x L ⁻¹' D)
  let f : Fin m → S → ℝ := fun j z => formValue (A (x + L z)) (L (b j))
  let a : ℕ → Fin m → E → ℝ := fun n j =>
    slide μ (localDiagonal U D A (L (b j))) (K n)
  have hZ : MeasurableSet Z := isOpen_ball.measurableSet.inter
    (hD.measurableSet.preimage (sectionMap_isometry x L).continuous.measurable)
  have hpos : ∀ z ∈ Z, c ≤ θ z := by
    intro z hz
    apply hθpos
    have hz' : ‖z‖ < 2 * R := by simpa [mem_ball, dist_zero_right] using hz.1
    change dist z 0 ≤ (4 * R) / 2
    simpa [dist_zero_right] using (show ‖z‖ ≤ (4 * R) / 2 by linarith)
  have ha (n : ℕ) (j : Fin m) : Continuous (a n j) :=
    (slide_contDiff (diagonal_integrable hi hU hD _).locallyIntegrable
      (hK n).2.2.1 (hK n).2.2.2.1).continuous
  have ha0 (n : ℕ) (j : Fin m) (y : E) : 0 ≤ a n j y := by
    apply integral_nonneg
    intro w
    exact mul_nonneg (localDiagonal_nonneg hp U _ w) ((hK n).2.2.2.2.2.1 (y - w))
  have hlim (z : S) (hz : z ∈ Z) (j : Fin m) :
      Tendsto (fun n => a n j (x + L z)) atTop (𝓝 (f j z)) := by
    have hzD : x + L z ∈ D := hz.2
    have hzU : x + L z ∈ U := by
      apply hx
      have hz' : ‖z‖ < 2 * R := by simpa [mem_ball, dist_zero_right] using hz.1
      have hnorm : ‖(x + L z) - x‖ ≤ 6 * R := by
        simp only [add_sub_cancel_left, L.norm_map]
        linarith
      simpa [mem_closedBall, dist_eq_norm] using hnorm
    have hc' := localDiagonal_continuousAt hU hD hA ⟨hzU, hzD⟩ (L (b j))
    have hh := IsAverageKernel.tendsto_at (diagonal_integrable hi hU hD _).locallyIntegrable
      hρ (fun n => (hK n).2) hc'
    have he : localDiagonal U D A (L (b j)) (x + L z) = f j z := by
      change (U ∩ D).indicator (fun z => formValue (A z) (L (b j))) (x + L z) = _
      exact indicator_of_mem (show x + L z ∈ U ∩ D from ⟨hzU, hzD⟩) _
    rw [he] at hh
    exact hh
  have hbound (n : ℕ) : (∑ j, translatedMass ν L θ (a n j) x) ≤ C :=
    hC (ρ n) (K n) (hK n).1 (hK n).2
  exact finite_mass_of_tests ν L x Z hZ hθ.continuous hc hθ0 hcpos hpos ha ha0 hlim hbound

end KahlerExtension
