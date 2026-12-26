module

public import KahlerExtension.Foundations.Pluripolar.DeepPoles
public import KahlerExtension.Foundations.Plurisubharmonic.ScalePSH
public import Mathlib.Analysis.Convex.Hull

/-!
# Convex combinations of finite plurisubharmonic functions

Passing to the convex hull preserves the uniform bounds needed for the pole construction. A
common lower bound at a single point prevents the resulting pole function from being
identically minus infinity.
-/

public section
noncomputable section

open Metric Set Filter Topology MeasureTheory
open scoped ENNReal
open KahlerExtension

namespace OTConverse

/-- Finite convex combinations of finite plurisubharmonic functions are plurisubharmonic. -/
theorem convexHull_psh {S : Set (ℂ → ℝ)}
    (hS : ∀ f ∈ S, IsPSHOn (fun z => (f z : EReal)) univ)
    {f : ℂ → ℝ} (hf : f ∈ convexHull ℝ S) :
    IsPSHOn (fun z => (f z : EReal)) univ := by
  have hconv : Convex ℝ {f : ℂ → ℝ | IsPSHOn (fun z => (f z : EReal)) univ} := by
    intro f hf g hg a b ha hb hab
    by_cases ha0 : a = 0
    · subst a
      have hb1 : b = 1 := by linarith
      subst b
      simpa using hg
    by_cases hb0 : b = 0
    · subst b
      have ha1 : a = 1 := by linarith
      subst a
      simpa using hf
    have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    change IsPSHOn (fun z => (((a • f + b • g) z : ℝ) : EReal)) univ
    have hh := (hf.pos_mul ha').add (hg.pos_mul hb')
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, EReal.coe_add, EReal.coe_mul] using hh
  exact (convexHull_min (fun g hg => hS g hg) hconv) hf

/-- Pointwise upper bounds are preserved by finite convex combinations. -/
theorem convexHull_pointwise_le {S : Set (ℂ → ℝ)} {f : ℂ → ℝ} {z : ℂ} {M : ℝ}
    (hS : ∀ g ∈ S, g z ≤ M) (hf : f ∈ convexHull ℝ S) : f z ≤ M := by
  have hconv : Convex ℝ {g : ℂ → ℝ | g z ≤ M} := by
    intro f hf g hg a b ha hb hab
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    nlinarith [mul_le_mul_of_nonneg_left hf ha, mul_le_mul_of_nonneg_left hg hb,
      congrArg (fun x : ℝ => x * M) hab]
  exact convexHull_min (fun g hg => hS g hg) hconv hf

/-- Pointwise lower bounds are preserved by finite convex combinations. -/
theorem convexHull_pointwise_ge {S : Set (ℂ → ℝ)} {f : ℂ → ℝ} {z : ℂ} {M : ℝ}
    (hS : ∀ g ∈ S, M ≤ g z) (hf : f ∈ convexHull ℝ S) : M ≤ f z := by
  have hconv : Convex ℝ {g : ℂ → ℝ | M ≤ g z} := by
    intro f hf g hg a b ha hb hab
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    nlinarith [mul_le_mul_of_nonneg_left hf ha, mul_le_mul_of_nonneg_left hg hb,
      congrArg (fun x : ℝ => x * M) hab]
  exact convexHull_min (fun g hg => hS g hg) hconv hf

/-- Arbitrarily deep convex combinations with a common peak force a global pole. -/
theorem polar_of_deep_convex_combinations {K : Set ℂ} {S : Set (ℂ → ℝ)} {p : ℂ}
    (hpsh : ∀ f ∈ S, IsPSHOn (fun z => (f z : EReal)) univ)
    (hpeak : ∀ f ∈ S, 0 ≤ f p)
    (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
    (hupper : ∀ (n : ℕ) f, f ∈ S → ∀ z ∈ ball p 8 ∪ ball (0 : ℂ) (n : ℝ), f z ≤ B n)
    (hdeep : ∀ M : ℝ, ∃ f ∈ convexHull ℝ S, ∀ z ∈ K, f z ≤ -M) :
    IsPluripolar K := by
  let d : ℕ → ℝ := fun n => 8 * (1 + B n) * (2 : ℝ) ^ n
  have hd (n : ℕ) : 0 < d n := by
    have hh := hB n
    dsimp [d]
    positivity
  choose f hf hneg using fun n : ℕ => hdeep (d n)
  let G : ℕ → ℂ → ℝ := fun n z => (f n z - B n) / d n
  have hfg (n : ℕ) : IsPSHOn (fun z => (f n z : EReal)) univ := convexHull_psh hpsh (hf n)
  have hgpsh (n : ℕ) : IsPSHOn (fun z => (G n z : EReal)) univ := by
    have hc := isPSHOn_const (-(B n) : ℝ) (EReal.coe_lt_top (-(B n))) (univ : Set ℂ)
    have hadd := (hfg n).add hc
    have hmul := hadd.pos_mul (inv_pos.mpr (hd n))
    simpa only [G, div_eq_mul_inv, sub_eq_add_neg, EReal.coe_mul, EReal.coe_add,
      mul_comm, Pi.zero_apply] using hmul
  have hbound (n : ℕ) (z : ℂ) (hz : z ∈ ball p 8 ∪ ball (0 : ℂ) (n : ℝ)) :
      f n z ≤ B n := convexHull_pointwise_le (fun g hg => hupper n g hg z hz) (hf n)
  have hfp (n : ℕ) : 0 ≤ f n p := convexHull_pointwise_ge hpeak (hf n)
  apply isPluripolar_of_negative_series hgpsh
  · intro n z hz
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hbound n z (Or.inl hz))) (le_of_lt (hd n))
  · intro n z hz
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hbound n z (Or.inr hz))) (le_of_lt (hd n))
  · intro n z hz
    dsimp [G]
    apply (div_le_iff₀ (hd n)).2
    have hh := hneg n z hz
    nlinarith [hB n, hd n]
  · intro n
    refine ⟨p, mem_closedBall_self (by norm_num), ?_⟩
    dsimp [G]
    apply (le_div_iff₀ (hd n)).2
    have hp2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have he : (-(1 / 2 : ℝ) ^ n) * d n = -(8 * (1 + B n)) := by
      dsimp [d]
      rw [show (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ by rw [div_pow, one_pow, one_div]]
      field_simp
    rw [he]
    linarith [hfp n, hB n]

end OTConverse
