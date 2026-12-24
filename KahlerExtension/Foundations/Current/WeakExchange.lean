module

public import KahlerExtension.Foundations.Current.CyclicLevi
public import KahlerExtension.Foundations.Current.TestIntegrable

/-!
# Distributional exchange of Levi directions

In Lemma 7.1 closedness allows differentiating a diagonal coefficient
in one complex direction and moving both derivatives to the other one.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {g : E → ℝ} {A : E → E →L[ℂ] E}
  {D U : Set E} [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- Let the coefficients of `A` be integrable on `U` ∩ `D`, and let its extension by zero satisfy
all closedness tests on `U`. For a smooth function g with compact support in `U`, the integral over
`D` of the diagonal coefficient in the direction `v` times the Levi form of g in the direction `w`
is unchanged when `v` and `w` are exchanged. -/
theorem weak_exchange (hi : ∀ a b : E, IntegrableOn (fun z => realTwoForm (A z) a b) (U ∩ D) μ)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
       ∀ a b c, exteriorTest μ D A f a b c = 0)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ U)
    (v w : E) :
    (∫ z in D, formValue (A z) v * leviValue g z w ∂μ) =
      ∫ z in D, formValue (A z) w * leviValue g z v ∂μ := by
  let t (a b : E) : E → ℝ := fun z =>
    cyclicValue (fderiv ℝ (fderiv ℝ g) z a) (A z) a b (Complex.I • b)
  have hgood (a b : E) : IntegrableOn (t a b) D μ ∧ (∫ z in D, t a b z ∂μ) = 0 := by
    let f : E → ℝ := fun z => fderiv ℝ g z a
    have hf : ContDiff ℝ ∞ f := (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hfc : HasCompactSupport f := hc.fderiv_apply ℝ a
    have hfs : tsupport f ⊆ U := (tsupport_fderiv_apply_subset ℝ a).trans hs
    have he (z : E) : fderiv ℝ f z = fderiv ℝ (fderiv ℝ g) z a := by
      dsimp [f]
      rw [fderiv_clm_apply ((hg.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) z)
        (differentiableAt_const a)]
      ext b
      have hs : IsSymmSndFDerivAt ℝ g z :=
        ((hg.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
      simpa using hs.eq b a
    have hint := cyclicValue_integrable (D := D) (U := U) (A := A)
      (hf.of_le (by simp)) hfc hfs hi a b (Complex.I • b)
    have hz := h f hf hfc hfs a b (Complex.I • b)
    refine ⟨?_, ?_⟩
    · simpa only [t, he] using hint
    · simpa only [exteriorTest, cyclicValue, t, he] using hz
  have hleviC (b : E) : Continuous (fun z => leviValue g z b) := by
    have hH : Continuous (fderiv ℝ (fderiv ℝ g)) :=
      ((hg.fderiv_right (m := 1) (by simp)).continuous_fderiv (by norm_num))
    unfold leviValue secondReal
    exact (((hH.clm_apply continuous_const).clm_apply continuous_const).add
      ((hH.clm_apply continuous_const).clm_apply continuous_const)).div_const 4
  have hleviK (b : E) : HasCompactSupport (fun z => leviValue g z b) := by
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport g)
    intro z hz
    by_contra hn
    have hng : z ∉ tsupport (fderiv ℝ g) := fun hh => hn ((tsupport_fderiv_subset ℝ) hh)
    have he := fderiv_of_notMem_tsupport ℝ hng
    apply hz
    simp [leviValue, secondReal, he]
  have hprod (a b : E) : IntegrableOn (fun z => formValue (A z) a * leviValue g z b) D μ := by
    obtain ⟨C, hC⟩ := (hleviC b).bounded_above_of_compact_support (hleviK b)
    have hiK : IntegrableOn (fun z => realTwoForm (A z) a (Complex.I • a)) (tsupport g ∩ D) μ :=
      (hi a (Complex.I • a)).mono_set (inter_subset_inter_left D hs)
    have hp := hiK.bdd_mul (hleviC b).aestronglyMeasurable (Filter.Eventually.of_forall hC)
    have hpK : IntegrableOn (fun z => leviValue g z b * realTwoForm (A z) a (Complex.I • a))
        (tsupport g) (μ.restrict D) := by
      simpa only [IntegrableOn, Measure.restrict_restrict hc.measurableSet] using hp
    have hpD := hpK.integrable_of_forall_notMem_eq_zero (fun z hz => by
      have hng : z ∉ tsupport (fderiv ℝ g) := fun hh => hz ((tsupport_fderiv_subset ℝ) hh)
      have he := fderiv_of_notMem_tsupport ℝ hng
      simp [leviValue, secondReal, he])
    have heq : (fun z => formValue (A z) a * leviValue g z b) =
        (fun z => (1 / 2 : ℝ) * (leviValue g z b * realTwoForm (A z) a (Complex.I • a))) := by
      funext z
      rw [realTwoForm_j]
      ring
    rw [heq]
    exact hpD.const_mul (1 / 2 : ℝ)
  have h1 := hgood w v
  have h2 := hgood (Complex.I • w) v
  have h3 := hgood v w
  have h4 := hgood (Complex.I • v) w
  have hX := hprod v w
  have hY := hprod w v
  have hs1 := integral_add h1.1 h2.1
  have hs2 := integral_sub (h1.1.add h2.1) h3.1
  have hs3 := integral_sub ((h1.1.add h2.1).sub h3.1) h4.1
  simp only [Pi.add_apply, Pi.sub_apply] at hs1 hs2 hs3
  have hz : (∫ z in D, t w v z + t (Complex.I • w) v z - t v w z - t (Complex.I • v) w z ∂μ) = 0 := by
    rw [hs3, hs2, hs1, h1.2, h2.2, h3.2, h4.2]
    ring
  have heq : (fun z => t w v z + t (Complex.I • w) v z - t v w z - t (Complex.I • v) w z) =
      (fun z => 8 * (formValue (A z) v * leviValue g z w - formValue (A z) w * leviValue g z v)) := by
    funext z
    exact cyclic_levi_identity (A z) (hg.of_le (by simp)) z v w
  rw [heq, integral_const_mul, integral_sub hX hY] at hz
  linarith

end KahlerExtension
