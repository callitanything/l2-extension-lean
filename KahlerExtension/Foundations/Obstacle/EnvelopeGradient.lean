module

public import KahlerExtension.Foundations.Obstacle.AverageSign
public import KahlerExtension.Foundations.Obstacle.AverageUpper
public import KahlerExtension.Foundations.Obstacle.AverageError
public import KahlerExtension.Foundations.Obstacle.GradientBound
public import KahlerExtension.Foundations.Obstacle.GradientPair
public import KahlerExtension.Foundations.Obstacle.GradientLimit

/-!
# A Lipschitz gradient for the obstacle envelope

Apply the uniform derivative criterion to the smooth averages
in Lemma 2.2 with a fixed kernel.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {C : ℝ}

/-- A nonnegative continuous plurisubharmonic function on the whole space with centered second
differences bounded above with constant `C > 0` is differentiable, and its derivative is Lipschitz
with constant `2 C`. -/
theorem gradient_of_upper_difference (hu : Continuous u)
    (hp : IsPSHOn (fun z => (u z : EReal)) univ) (h0 : ∀ z, 0 ≤ u z)
    (hC : 0 < C) (h : HasUpperDifference C u) :
    Differentiable ℝ u ∧ LipschitzWith ⟨2 * C, by positivity⟩ (fderiv ℝ u) := by
  obtain ⟨k, hks, hkc, hksupp, hk0, hki, hkrot⟩ :=
    exists_positive_kernel (complexVolume E) (zero_lt_one' ℝ)
  have hk : IsAverageKernel (complexVolume E) 1 k :=
    ⟨zero_lt_one, hks, hkc, hksupp, hk0, hki, hkrot⟩
  let ρ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let F : ℕ → E → ℝ := fun n => dilatedAverage (complexVolume E) k (ρ n) u
  have hρ (n : ℕ) : 0 < ρ n := by dsimp [ρ]; positivity
  have hρlim : Tendsto ρ atTop (𝓝 0) := by
    simpa [ρ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hF (n : ℕ) : ContDiff ℝ ∞ (F n) := dilatedAverage_contDiff hu hk (hρ n)
  have hLip (n : ℕ) : LipschitzWith ⟨2 * C, by positivity⟩ (fderiv ℝ (F n)) :=
    (h.dilated hu hk (ρ n)).gradient_bound hC.le (hF n)
      (fun x v => (dilatedAverage_lower hu hp h0 hk (hρ n) x).2 v)
  have hbounds (n : ℕ) (z : E) : 0 ≤ F n z - u z ∧ F n z - u z ≤ C * (ρ n) ^ 2 := by
    have hl := (dilatedAverage_lower hu hp h0 hk (hρ n) z).1
    have hr := dilatedAverage_upper hu h hC.le hk (ρ n) z
    constructor <;> linarith
  have hlim (z : E) : Tendsto (fun n => F n z) atTop (𝓝 (u z)) := by
    have hb : Tendsto (fun n => C * (ρ n) ^ 2) atTop (𝓝 0) := by
      have hh := (hρlim.pow 2).const_mul C
      simpa using hh
    have hh : Tendsto (fun n => F n z - u z) atTop (𝓝 0) :=
      squeeze_zero (fun n => (hbounds n z).1) (fun n => (hbounds n z).2) hb
    have hr := hh.add_const (u z)
    simpa using hr
  apply gradient_limit (fun n => (hF n).differentiable (by simp)) hLip hlim
  intro ε hε
  let d := ε / (8 * (2 * C))
  have hd : 0 < d := by dsimp [d]; positivity
  have hsmall : 4 * (2 * C) * d ≤ ε := by dsimp [d]; field_simp; linarith
  have hevent : ∀ᶠ n in atTop, ρ n < d := hρlim.eventually (eventually_lt_nhds hd)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine ⟨N, ?_⟩
  intro n hn m hm z
  have hdn : ρ n ≤ d := (hN n hn).le
  have hdm : ρ m ≤ d := (hN m hm).le
  have hdn2 : (ρ n) ^ 2 ≤ d ^ 2 := sq_le_sq₀ (hρ n).le hd.le |>.2 hdn
  have hdm2 : (ρ m) ^ 2 ≤ d ^ 2 := sq_le_sq₀ (hρ m).le hd.le |>.2 hdm
  have hclose (x : E) : |F n x - F m x| ≤ (2 * C) * d ^ 2 := by
    rw [abs_le]
    have hn' := hbounds n x
    have hm' := hbounds m x
    have ha := mul_le_mul_of_nonneg_left hdn2 hC.le
    have hb := mul_le_mul_of_nonneg_left hdm2 hC.le
    constructor <;> nlinarith
  have hh := gradient_distance ((hF n).differentiable (by simp))
    ((hF m).differentiable (by simp)) (hLip n) (hLip m) hd hclose z
  exact hh.trans hsmall

end KahlerExtension
