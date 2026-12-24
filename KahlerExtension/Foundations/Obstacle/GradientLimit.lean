module

public import KahlerExtension.Foundations.Obstacle.GradientEstimate
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Uniform convergence of derivatives

The original envelope in Lemma 2.2 is differentiable with a
Lipschitz gradient if the gradients are uniformly Cauchy.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {u : E → ℝ}

/-- Let `F n` be differentiable functions whose derivatives are Lipschitz with a common constant
`K` and are uniformly Cauchy on the whole space. If `F n` converges pointwise to `u`, then `u` is
differentiable and its derivative is Lipschitz with constant `K`. -/
theorem gradient_limit {K : NNReal} {F : ℕ → E → ℝ}
    (hf : ∀ n, Differentiable ℝ (F n))
    (hL : ∀ n, LipschitzWith K (fderiv ℝ (F n)))
    (he : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (u x)))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ x,
      ‖fderiv ℝ (F n) x - fderiv ℝ (F m) x‖ ≤ ε) :
    Differentiable ℝ u ∧ LipschitzWith K (fderiv ℝ u) := by
  let D : ℕ → E → (E →L[ℝ] ℝ) := fun n => fderiv ℝ (F n)
  have hseq (x : E) : CauchySeq (fun n => D n x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hc (ε / 2) (by positivity)
    refine ⟨N, ?_⟩
    intro n hn m hm
    have hh := hN n hn m hm x
    rw [dist_eq_norm]
    linarith
  choose G hG using fun x => cauchySeq_tendsto_of_complete (hseq x)
  have huni : TendstoUniformly D G atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hc (ε / 2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn x
    have hh : dist (D n x) (G x) ≤ ε / 2 := by
      apply le_of_tendsto ((tendsto_const_nhds.dist (hG x)))
      filter_upwards [eventually_ge_atTop N] with m hm
      simpa [dist_eq_norm] using hN n hn m hm x
    rw [dist_comm]
    linarith
  have hder (x : E) : HasFDerivAt u (G x) x :=
    hasFDerivAt_of_tendstoUniformly huni (fun n x => (hf n x).hasFDerivAt) he x
  refine ⟨fun x => (hder x).differentiableAt, ?_⟩
  have heq : fderiv ℝ u = G := by
    funext x
    exact (hder x).fderiv
  rw [heq]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply le_of_tendsto ((hG x).dist (hG y))
  exact Filter.Eventually.of_forall (fun n => (hL n).dist_le_mul x y)

end KahlerExtension
