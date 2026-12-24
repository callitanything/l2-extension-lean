module

public import KahlerExtension.Cutoffs.Smooth.Exhaust
public import KahlerExtension.Cutoffs.Distance.Trace
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# From smooth cutoffs to weak removability

Lemma 3.1(b). Reindex a smooth family by positive real radii and use
the directional consequence of (3.1) on the ball.
-/

public section

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {D : Set E} {A : E → E →L[ℂ] E} {n : ℕ} {χ : E → ℝ}

omit [FiniteDimensional ℂ E] in
/-- At a point of D a cutoff χ of index n satisfies (R |`barD χ x v`|)² ≤ 4 `formValue (A x) v`
for every 0 < R ≤ 2ⁿ. Here `barD` is twice the antiholomorphic derivative. -/
theorem IsSmoothCutoff.barD_sq_le (h : IsSmoothCutoff D A n χ)
    {x : E} (hx : x ∈ D) (v : E) {R : ℝ} (hR : 0 < R) (hle : R ≤ (2 : ℝ) ^ n) :
    (R * ‖barD (fun y => (χ y : ℂ)) x v‖) ^ 2 ≤ 4 * formValue (A x) v := by
  have hdx : DifferentiableAt ℝ χ x := (h.1.differentiable (by simp)).differentiableAt
  have hbound := h.2.2.2.2 x hx v
  rw [normSq_dzPart] at hbound
  rw [mul_pow, norm_barD_ofReal_sq hdx]
  have hs : (fderiv ℝ χ x v) ^ 2 + (fderiv ℝ χ x (Complex.I • v)) ^ 2 ≤
      4 * ((4 : ℝ) ^ n)⁻¹ * formValue (A x) v := by linarith
  have hR2 : R ^ 2 ≤ (4 : ℝ) ^ n := by
    have ht := (sq_le_sq₀ hR.le (by positivity : 0 ≤ (2 : ℝ) ^ n)).2 hle
    have he : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rwa [he] at ht
  have hcancel : R ^ 2 * ((4 : ℝ) ^ n)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one₀ (by positivity : 0 < (4 : ℝ) ^ n)).2 hR2
  have hq : 0 ≤ formValue (A x) v := by
    have hn : 0 ≤ Complex.normSq (dzPart (fderiv ℝ χ x) v) := Complex.normSq_nonneg _
    have hpow : 0 < ((4 : ℝ) ^ n)⁻¹ := by positivity
    have := h.2.2.2.2 x hx v
    nlinarith
  calc
    _ ≤ R ^ 2 * (4 * ((4 : ℝ) ^ n)⁻¹ * formValue (A x) v) := mul_le_mul_of_nonneg_left hs (sq_nonneg R)
    _ = 4 * (R ^ 2 * ((4 : ℝ) ^ n)⁻¹) * formValue (A x) v := by ring
    _ ≤ 4 * formValue (A x) v := by nlinarith

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {B : Set E} {m : ℕ}

/-- Cutoffs as in Lemma 3.1(a) for a continuous nonnegative form with finite trace mass on B ∩ D
give a family of small cutoffs, indexed by R > 0, for the test set B. Both D and B are open. -/
theorem HasSmoothCutoffs.small (h : HasSmoothCutoffs D A) (hD : IsOpen D)
    (hB : IsOpen B) (b : OrthonormalBasis (Fin m) ℂ E)
    (hA : ContinuousOn A D) (hp : ∀ x ∈ D, ∀ v, 0 ≤ formValue (A x) v)
    (hm : (∫⁻ z in B ∩ D, ENNReal.ofReal (traceDensity b (formValue ∘ A) z) ∂μ) < ∞) :
    HasSmallCutoffs μ D B := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨χ, hχ, hχ1⟩ := h.eventually_one
  let ψ : ℝ → E → ℝ := fun R => χ ⌈R⌉₊
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro R hR
    have hh := hχ ⌈R⌉₊
    have hc1 : ContDiff ℝ 1 (χ ⌈R⌉₊) := hh.1.of_le (by simp)
    refine ⟨lipschitzWith_of_compact_support hc1.locallyLipschitz hh.2.1, hh.2.2.1, ?_⟩
    intro x
    have hx := hh.2.2.2.1 x
    rw [abs_of_nonneg hx.1]
    exact hx.2
  · intro x hx
    have ht : Tendsto (fun R : ℝ => ⌈R⌉₊) atTop atTop := tendsto_nat_ceil_atTop
    have hh : (fun R : ℝ => ψ R x) =ᶠ[atTop] (fun _ => 1) := ht.eventually (hχ1 x hx)
    exact tendsto_const_nhds.congr' hh.symm
  · intro v
    refine ⟨fun x => 4 * formValue (A x) v, (integrableOn_formValue_of_trace hD hB b hA hp hm v).const_mul 4, ?_⟩
    intro R hR
    have hle : R ≤ (2 : ℝ) ^ ⌈R⌉₊ := by
      have hceil : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
      have hpow : (⌈R⌉₊ : ℝ) ≤ (2 : ℝ) ^ ⌈R⌉₊ := by
        exact_mod_cast (Nat.lt_two_pow_self (n := ⌈R⌉₊)).le
      exact hceil.trans hpow
    filter_upwards [ae_restrict_mem (hB.inter hD).measurableSet] with x hx
    exact (hχ ⌈R⌉₊).barD_sq_le hx.2 v hR hle

end KahlerExtension
