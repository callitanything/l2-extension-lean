module

public import KahlerExtension.Foundations.Levi.LeviChain
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Smooth bounded contractions approximating the identity

For Lemma 3.4(b), use a smooth bounded function whose derivative
has modulus at most one. On the nonnegative axis it increases to
the identity as the scale increases.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace KahlerExtension

/-- The smooth bounded contraction x / √(1 + (x / (n + 1))²) of the real line, with values of
modulus less than n + 1. -/
def saturation (n : ℕ) (x : ℝ) : ℝ :=
  x / Real.sqrt (1 + (x / ((n : ℝ) + 1)) ^ 2)

/-- Each saturation is of class C¹ on the real line. -/
theorem saturation_smooth (n : ℕ) : ContDiff ℝ 1 (saturation n) := by
  have hp (x : ℝ) : 0 < 1 + (x / ((n : ℝ) + 1)) ^ 2 := by positivity
  have hs : ContDiff ℝ 1 (fun x : ℝ => Real.sqrt (1 + (x / ((n : ℝ) + 1)) ^ 2)) := by
    apply ContDiff.sqrt
    · fun_prop
    · intro x
      exact ne_of_gt (hp x)
  unfold saturation
  apply contDiff_id.div hs
  intro x
  exact ne_of_gt (Real.sqrt_pos.mpr (hp x))

/-- The derivative of each saturation has modulus at most one. -/
theorem saturation_deriv (n : ℕ) (x : ℝ) : |deriv (saturation n) x| ≤ 1 := by
  let N : ℝ := (n : ℝ) + 1
  let q : ℝ := 1 + (x / N) ^ 2
  let r : ℝ := Real.sqrt q
  have hN : 0 < N := by dsimp [N]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have hr2 : r ^ 2 = q := Real.sq_sqrt hq.le
  have hr1 : 1 ≤ r := (Real.one_le_sqrt).2 (by dsimp [q]; nlinarith [sq_nonneg (x / N)])
  have hd : HasDerivAt (saturation n) (1 / r ^ 3) x := by
    have hbase : HasDerivAt (fun x : ℝ => 1 + (x / N) ^ 2) (2 * (x / N) / N) x := by
      convert (hasDerivAt_const x (1 : ℝ)).fun_add (((hasDerivAt_id x).div_const N).fun_pow 2) using 1 <;> simp [id_eq]; ring
    have hroot := hbase.sqrt (ne_of_gt hq)
    have hdiv := (hasDerivAt_id x).div hroot (ne_of_gt hr)
    change HasDerivAt (fun x : ℝ => x / Real.sqrt (1 + (x / N) ^ 2)) _ x at hdiv
    have he : (1 * r - x * ((2 * (x / N) / N) / (2 * r))) / r ^ 2 = 1 / r ^ 3 := by
      field_simp
      dsimp [q] at hr2
      field_simp at hr2
      nlinarith
    convert hdiv using 1
    · rfl
    · simpa [q, r] using he.symm
  rw [hd.deriv, abs_of_nonneg (by positivity : 0 ≤ 1 / r ^ 3)]
  have hr3 : 1 ≤ r ^ 3 := one_le_pow₀ hr1
  exact (div_le_one (by positivity : 0 < r ^ 3)).2 hr3

/-- For x ≥ 0 the saturation of index n lies between 0 and the smaller of x and n + 1. -/
theorem saturation_bounds (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ saturation n x ∧ saturation n x ≤ x ∧ saturation n x ≤ (n : ℝ) + 1 := by
  let N : ℝ := (n : ℝ) + 1
  let r : ℝ := Real.sqrt (1 + (x / N) ^ 2)
  have hN : 0 < N := by dsimp [N]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : 1 ≤ r := by
    dsimp [r]
    exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (x / N)])
  have hr2 : r ^ 2 = 1 + (x / N) ^ 2 := by dsimp [r]; rw [Real.sq_sqrt (by positivity)]
  have hn : 0 ≤ N * r := mul_nonneg hN.le hr.le
  have hsq : (N * r) ^ 2 = N ^ 2 + x ^ 2 := by
    have he : N ^ 2 * r ^ 2 = N ^ 2 + x ^ 2 := by
      rw [hr2]
      field_simp
    nlinarith
  change 0 ≤ x / r ∧ x / r ≤ x ∧ x / r ≤ N
  refine ⟨div_nonneg hx hr.le, ?_, ?_⟩
  · apply (div_le_iff₀ hr).2
    nlinarith
  · apply (div_le_iff₀ hr).2
    nlinarith [sq_nonneg (N * r - x)]

/-- The saturations converge pointwise to the identity as n → ∞. -/
theorem saturation_tendsto (x : ℝ) :
    Tendsto (fun n => saturation n x) atTop (𝓝 x) := by
  have hi : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hx : Tendsto (fun n : ℕ => x / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hi.const_mul x
  have hs : Tendsto (fun n : ℕ => Real.sqrt (1 + (x / ((n : ℝ) + 1)) ^ 2))
      atTop (𝓝 1) := by
    have hsum : Tendsto (fun n : ℕ => 1 + (x / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hx.pow 2)
    simpa only [Real.sqrt_one, Function.comp_def] using
      (Real.continuous_sqrt.continuousAt (x := 1)).tendsto.comp hsum
  change Tendsto ((fun _ : ℕ => x) / (fun n : ℕ => Real.sqrt (1 + (x / ((n : ℝ) + 1)) ^ 2))) atTop (𝓝 x)
  simpa using (tendsto_const_nhds (x := x)).div hs (by norm_num : (1 : ℝ) ≠ 0)

end KahlerExtension
