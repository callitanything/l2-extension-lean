module

public import KahlerExtension.Foundations.Current.Form
public import KahlerExtension.Foundations.Weak.Phase
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Compactly supported smooth cutoffs

Equation (3.1) is expressed on the quadratic form for all directions.
The functions are defined globally by zero extension. Compact subsets
are required to lie inside a plateau from some index onwards.
-/

@[expose] public section

noncomputable section

open Set Topology Filter
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {D : Set E} {A : E → E →L[ℂ] E}
  {χ : E → ℝ} {n : ℕ}

/-- The individual requirements at one index of Lemma 3.1(a). -/
def IsSmoothCutoff (D : Set E) (A : E → E →L[ℂ] E) (n : ℕ) (χ : E → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D ∧
    (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧
    ∀ x ∈ D, ∀ v, Complex.normSq (dzPart (fderiv ℝ χ x) v) ≤
      ((4 : ℝ) ^ n)⁻¹ * formValue (A x) v

/-- Existence with a prescribed compact plateau. -/
def HasSmoothPlateaus (D : Set E) (A : E → E →L[ℂ] E) : Prop :=
  ∀ n : ℕ, ∀ K : Set E, IsCompact K → K ⊆ D →
    ∃ χ, IsSmoothCutoff D A n χ ∧ ∀ z ∈ K, χ z = 1

/-- A single sequence giving eventual equality on every compact subset. -/
def HasSmoothCutoffs (D : Set E) (A : E → E →L[ℂ] E) : Prop :=
  ∃ χ : ℕ → E → ℝ, (∀ n, IsSmoothCutoff D A n (χ n)) ∧
    ∀ K : Set E, IsCompact K → K ⊆ D → ∀ᶠ n in atTop, ∀ z ∈ K, χ n z = 1

/-- A smooth function χ with values in [0, 1] and compact support in D is a cutoff of index n if,
for some R ≥ 2 · 2ⁿ, its real differential satisfies |dχ(v)| ≤ √(8 `formValue (A x) v`) / R on D.
The form is assumed nonnegative on D. -/
theorem isSmoothCutoff_of_fderiv_bound (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ D) (hb : ∀ y, χ y ∈ Icc (0 : ℝ) 1)
    (hp : ∀ x ∈ D, ∀ v, 0 ≤ formValue (A x) v)
    {R : ℝ} (hR : 2 * (2 : ℝ) ^ n ≤ R)
    (hd : ∀ x ∈ D, ∀ v, |fderiv ℝ χ x v| ≤ Real.sqrt (8 * formValue (A x) v) / R) :
    IsSmoothCutoff D A n χ := by
  refine ⟨hχ, hc, hs, hb, ?_⟩
  intro x hx v
  have hRpos : 0 < R := lt_of_lt_of_le (by positivity : 0 < 2 * (2 : ℝ) ^ n) hR
  have hq : 0 ≤ formValue (A x) v := hp x hx v
  have hI : formValue (A x) (Complex.I • v) = formValue (A x) v := by
    rw [formValue_smul]
    simp
  have hsqrt : (Real.sqrt (8 * formValue (A x) v)) ^ 2 = 8 * formValue (A x) v :=
    Real.sq_sqrt (by positivity)
  have hroot : 0 ≤ Real.sqrt (8 * formValue (A x) v) / R := by positivity
  have hv := hd x hx v
  have hvI := hd x hx (Complex.I • v)
  rw [hI] at hvI
  have hv2 : (fderiv ℝ χ x v) ^ 2 ≤ (Real.sqrt (8 * formValue (A x) v) / R) ^ 2 := by
    simpa only [sq_abs] using ((sq_le_sq₀ (abs_nonneg _) hroot).2 hv)
  have hvI2 : (fderiv ℝ χ x (Complex.I • v)) ^ 2 ≤ (Real.sqrt (8 * formValue (A x) v) / R) ^ 2 := by
    simpa only [sq_abs] using ((sq_le_sq₀ (abs_nonneg _) hroot).2 hvI)
  have hR2 : 4 * (4 : ℝ) ^ n ≤ R ^ 2 := by
    have hh := (sq_le_sq₀ (show 0 ≤ 2 * (2 : ℝ) ^ n by positivity) hRpos.le).2 hR
    have he : (2 * (2 : ℝ) ^ n) ^ 2 = 4 * (4 : ℝ) ^ n := by
      calc
        _ = 4 * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := by ring
        _ = _ := by rw [← mul_pow]; norm_num
    rwa [he] at hh
  rw [normSq_dzPart]
  have hp4 : 0 < (4 : ℝ) ^ n := by positivity
  have hR2pos : 0 < R ^ 2 := sq_pos_of_pos hRpos
  have hcomp : 4 * formValue (A x) v / R ^ 2 ≤ ((4 : ℝ) ^ n)⁻¹ * formValue (A x) v := by
    have hb : (4 : ℝ) / R ^ 2 ≤ 1 / (4 : ℝ) ^ n := by
      apply (div_le_div_iff₀ hR2pos hp4).2
      simpa using hR2
    calc
      _ = (4 / R ^ 2) * formValue (A x) v := by ring
      _ ≤ (1 / (4 : ℝ) ^ n) * formValue (A x) v := mul_le_mul_of_nonneg_right hb hq
      _ = _ := by simp
  calc
    _ ≤ ((Real.sqrt (8 * formValue (A x) v) / R) ^ 2 +
      (Real.sqrt (8 * formValue (A x) v) / R) ^ 2) / 4 := by linarith
    _ = 4 * formValue (A x) v / R ^ 2 := by rw [div_pow, hsqrt]; ring
    _ ≤ _ := hcomp

end KahlerExtension
