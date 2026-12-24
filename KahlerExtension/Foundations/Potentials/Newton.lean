module

public import KahlerExtension.Foundations.AffineSection.Volume
public import KahlerExtension.Foundations.Potentials.RadialKernel
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Complex
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian

/-!
# The Newtonian potential of the trace

For Theorem 1.2(b). The Laplacian is four times the trace of the Levi form. Convolution
with the Newtonian kernel gives a locally integrable function with a given trace, and a
function with the mean value property for radial kernels is smooth.

The complex dimension is at least two, because the power $\lVert x\rVert^{2-m}$ in real
dimension $m$ gives no fundamental solution for $m=2$.
-/

public section

set_option linter.unusedSectionVars false

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff Convolution

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

section Newton

attribute [local instance] InnerProductSpace.complexToReal

open Laplacian

omit [MeasurableSpace E] [BorelSpace E] in
/-- The real Laplacian is four times the trace of the Levi form. -/
theorem laplacian_eq_sum_levi {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ E) (g : E → ℝ) (x : E) :
    Δ g x = 4 * ∑ j, leviValue g x (b j) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_orthonormalBasis b.complexToReal,
    Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.sum_univ_two, OrthonormalBasis.complexToReal_apply, leviValue, secondReal]
  simp
  ring

/-- The Newtonian kernel transported to a complex inner product space. -/
theorem exists_newton_kernel (hdim : 2 ≤ Module.finrank ℂ E) :
    ∃ N : E → ℝ, LocallyIntegrable N (complexVolume E) ∧
      ∀ g : E → ℝ, ContDiff ℝ 2 g → HasCompactSupport g → ∀ t,
        ∫ x, Δ g x * N (x - t) ∂complexVolume E = -g t := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  let n := Module.finrank ℝ E
  have hn : n = 2 * Module.finrank ℂ E := finrank_real_of_complex E
  let l : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ E).repr
  have hmp : MeasurePreserving l (complexVolume E) volume := l.measurePreserving
  have hemb : MeasurableEmbedding l := l.toHomeomorph.measurableEmbedding
  refine ⟨fun x => TauCeti.newtonianKernel n (l x), ?_, ?_⟩
  · intro x
    obtain ⟨S, hS, hi⟩ := TauCeti.locallyIntegrable_newtonianKernel n (l x)
    refine ⟨l ⁻¹' S, l.continuous.continuousAt hS, ?_⟩
    exact (hmp.integrableOn_comp_preimage hemb).2 hi
  · intro g hg hc t
    have h := TauCeti.integral_laplacian_mul_newtonianKernel_sub (n := n) (by omega) (by omega)
      (f := g ∘ l.symm) (hg.comp l.symm.contDiff) (hc.comp_homeomorph l.symm.toHomeomorph) (l t)
    rw [TauCeti.laplacian_comp_linearIsometryEquiv_right] at h
    rw [← hmp.integral_comp hemb] at h
    simpa [map_sub] using h

/-- The convolution of a locally integrable function with a compactly supported integrable
function is locally integrable. -/
theorem locallyIntegrable_convolution {μ : Measure E} [μ.IsAddHaarMeasure] {N τ : E → ℝ}
    (hN : LocallyIntegrable N μ) (hτ : Integrable τ μ) (hc : HasCompactSupport τ) :
    LocallyIntegrable (N ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] τ) μ := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  intro x
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : E)
  let S : Set E := closedBall 0 (‖x‖ + 1 + R)
  refine ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩
  have h1 : Integrable (S.indicator N) μ :=
    (hN.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  have h2 : Integrable (S.indicator N ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] τ) μ :=
    h1.integrable_convolution _ hτ
  refine (h2.integrableOn (s := ball x 1)).congr_fun ?_ measurableSet_ball
  intro y hy
  apply MeasureTheory.indicator_convolution_eq_of_forall_sub_mem
  intro t ht
  have h3 : ‖y - t‖ ≤ R := by simpa using hR (subset_tsupport _ ht)
  have h4 : ‖y - x‖ < 1 := by simpa [dist_eq_norm] using hy
  have h5 : ‖t‖ ≤ ‖y - t‖ + ‖y - x‖ + ‖x‖ := by
    have : t = -(y - t) + (y - x) + x := by abel
    calc ‖t‖ = ‖-(y - t) + (y - x) + x‖ := by rw [← this]
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact (norm_add_le _ _).trans (by rw [norm_neg]))
  simp only [S, mem_closedBall_zero_iff]
  linarith

/-- A potential with prescribed trace of its distributional Levi form. -/
theorem exists_trace_potential (hdim : 2 ≤ Module.finrank ℂ E) {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℂ E) {τ : E → ℝ}
    (hτ : Integrable τ (complexVolume E)) (hc : HasCompactSupport τ) :
    ∃ u : E → ℝ, LocallyIntegrable u (complexVolume E) ∧
      ∀ g : E → ℝ, ContDiff ℝ 2 g → HasCompactSupport g →
        ∫ z, u z * ∑ j, leviValue g z (b j) ∂complexVolume E =
          ∫ z, τ z * g z ∂complexVolume E := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨N, hN, hNe⟩ := exists_newton_kernel (E := E) hdim
  refine ⟨fun z => -4 * (N ⋆[ContinuousLinearMap.lsmul ℝ ℝ, complexVolume E] τ) z,
    (locallyIntegrable_convolution hN hτ hc).smul (-4 : ℝ), ?_⟩
  intro g hg hgc
  have h := TauCeti.integral_laplacian_mul_convolution_of_forall_integral_laplacian_mul_sub
    hN hg hgc (hNe g hg hgc) hτ hc
  have h1 : (fun z => -4 * (N ⋆[ContinuousLinearMap.lsmul ℝ ℝ, complexVolume E] τ) z *
      ∑ j, leviValue g z (b j)) = fun z => -(Δ g z *
        (N ⋆[ContinuousLinearMap.lsmul ℝ ℝ, complexVolume E] τ) z) := by
    funext z
    rw [laplacian_eq_sum_levi b]
    ring
  rw [h1, integral_neg, h, neg_neg]
  simp only [mul_comm]

/-- Harmonic functions are smooth. -/
theorem harmonic_contDiffOn {V : Set E} (hV : IsOpen V) {H : E → ℝ}
    (hH : InnerProductSpace.HarmonicOnNhd H V) : ContDiffOn ℝ ∞ H V := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  intro x hx
  obtain ⟨R, hR, hRV⟩ := nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hx)
  obtain ⟨k, hk⟩ := exists_radial_kernel (complexVolume E) (half_pos hR)
  let F := (closedBall x R).indicator H
  have hF : Integrable F (complexVolume E) :=
    ((hH.contDiffOn.continuousOn.mono hRV).integrableOn_compact
      (isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall
  have hs : ContDiff ℝ ∞ (slide (complexVolume E) F k) :=
    slide_contDiff hF.locallyIntegrable hk.1.2.1 hk.1.2.2.1
  apply ContDiffAt.contDiffWithinAt
  apply hs.contDiffAt.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x (half_pos hR)] with y hy
  have hsub : closedBall y (R / 2) ⊆ closedBall x R := by
    intro z hz
    have := dist_triangle z y x
    simp only [mem_closedBall, mem_ball] at *
    linarith
  rw [slide_congr (g := H) hk.1.2.2.2.1 (fun z hz => indicator_of_mem (hsub hz) H)]
  exact (hk.slide_eq (fun z hz => hH z (hRV (hsub hz)))).symm

end Newton

end KahlerExtension
