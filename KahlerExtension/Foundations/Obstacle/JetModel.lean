module

public import KahlerExtension.Foundations.Obstacle.DilatedAverage

/-!
# The second order model at a point

Evaluate the complex trace on the model used in the comparison
argument for Lemma 2.2. Only the diagonal of the bilinear part
is needed.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {c : ℝ} {L : Set E} {x : E}
  {l : E →L[ℝ] ℝ} {P : E →L[ℝ] E →L[ℝ] ℝ}

/-- A real second order polynomial in the displacement from x. -/
def jetModel (x : E) (c : ℝ) (l : E →L[ℝ] ℝ)
    (P : E →L[ℝ] E →L[ℝ] ℝ) (z : E) : ℝ :=
  c + l (z - x) + P (z - x) (z - x) / 2

/-- The second-order polynomial `jetModel x c l P` is smooth. -/
theorem jetModel_contDiff : ContDiff ℝ ∞ (jetModel x c l P) := by
  unfold jetModel
  fun_prop

/-- The second derivative of `jetModel x c l P` at any point, evaluated twice on `v`, is `P v v`.
The form `P` need not be symmetric. -/
theorem jetModel_second (z v : E) :
    secondReal (jetModel x c l P) z v = P v v := by
  let d : E → E := fun z => z - x
  have hd (z : E) : HasFDerivAt d (ContinuousLinearMap.id ℝ E) z := by
    simpa [d] using (hasFDerivAt_id z).sub_const x
  have hPd (z : E) : HasFDerivAt (fun z => P (d z)) P z := by
    have hh := P.hasFDerivAt.comp z (hd z)
    convert hh using 1
    · funext w
      rfl
    · simp
  have hgrad (z : E) : fderiv ℝ (jetModel x c l P) z =
      l + (1 / 2 : ℝ) • (P (d z) + P.flip (d z)) := by
    have hlin := l.hasFDerivAt.comp z (hd z)
    have hquad := (hPd z).clm_apply (hd z)
    have hall := ((hlin.const_add c).add (hquad.const_mul (1 / 2 : ℝ)))
    have he : jetModel x c l P = fun z => c + l (d z) + P (d z) (d z) / 2 := rfl
    rw [he]
    have hfunEq : (fun z => c + l (d z) + P (d z) (d z) / 2) =
        (fun z => c + l (d z)) + (fun z => (1 / 2 : ℝ) * P (d z) (d z)) := by
      funext w
      simp only [Pi.add_apply]
      ring
    rw [hfunEq]
    convert hall.fderiv using 1
    · ext w
      simp
    · simp
  have hfun : fderiv ℝ (jetModel x c l P) =
      fun z => l + (1 / 2 : ℝ) • (P (d z) + P.flip (d z)) := funext hgrad
  have hg : HasFDerivAt (fderiv ℝ (jetModel x c l P))
      ((1 / 2 : ℝ) • (P + P.flip)) z := by
    rw [hfun]
    have h1 := (hPd z).add (P.flip.hasFDerivAt.comp z (hd z))
    have h2 := (h1.const_smul (1 / 2 : ℝ)).const_add l
    convert h2 using 1
    · funext w
      rfl
    · ext v w
      simp [smul_eq_mul]
  unfold secondReal
  rw [hg.fderiv]
  simp [smul_eq_mul]
  ring

end KahlerExtension
