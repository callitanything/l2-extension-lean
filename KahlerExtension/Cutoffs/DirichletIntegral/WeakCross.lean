module

public import KahlerExtension.Foundations.Averages.WeakOriginal
public import KahlerExtension.Cutoffs.DirichletIntegral.ErrorPair
public import KahlerExtension.Foundations.Levi.LeviRules

/-!
# The Levi sign across the defect

Test with the cutoffs and control both real second derivatives in Lemma 3.4(b).
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {D N : Set E} {u : E → ℝ} {χ : ℕ → E → ℝ}

/-- Let N be open with an energy cutoff sequence for D, and let u satisfy a directional bound on
N in every direction. If the distributional Levi form of u is nonnegative on D, it is nonnegative
on N. -/
theorem HasWeakLevi.cross (h : HasWeakLevi D u)
    (hN : IsOpen N) (hχ : IsEnergyCutoffSequence D N χ)
    (hd : ∀ v : E, ∃ C : ℝ, DirectionalBound N u v C) :
    HasWeakLevi N u := by
  intro g hg hgc hgs hg0 v
  let e : ℕ → E → ℝ := fun n => χ n * g - g
  have he (n : ℕ) : ContDiff ℝ 2 (e n) :=
    (((hχ.1 n).1.of_le (by simp)).mul hg).sub hg
  have hec (n : ℕ) : HasCompactSupport (e n) := hgc.mul_left.sub hgc
  have hes (n : ℕ) : tsupport (e n) ⊆ N := by
    apply (tsupport_sub (χ n * g) g).trans
    exact (union_subset tsupport_mul_subset_right Subset.rfl).trans hgs
  have hsecond (f : E → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
      (hfs : tsupport f ⊆ N) (w : E) :
      Integrable (fun z => u z * secondReal f z w) (complexVolume E) := by
    let d : E → ℝ := fun z => fderiv ℝ f z w
    have hdc : ContDiff ℝ 1 d :=
      ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
    have hds : tsupport d ⊆ N := (tsupport_fderiv_apply_subset ℝ w).trans hfs
    obtain ⟨C, hC⟩ := hd w
    have hi := (hC d hdc (hfc.fderiv_apply ℝ w) hds).1
    have hident (z : E) : fderiv ℝ d z w = secondReal f z w := by
      have hf' : DifferentiableAt ℝ (fderiv ℝ f) z :=
        ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z)
      dsimp [d, secondReal]
      rw [fderiv_clm_apply hf' (differentiableAt_const w)]
      simp
    simpa only [hident] using hi
  have hlevi (f : E → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
      (hfs : tsupport f ⊆ N) :
      Integrable (fun z => u z * leviValue f z v) (complexVolume E) := by
    have hi := ((hsecond f hf hfc hfs v).add
      (hsecond f hf hfc hfs (Complex.I • v))).div_const 4
    convert hi using 1
    funext z
    simp only [Pi.add_apply, leviValue]
    ring
  obtain ⟨C₁, h₁⟩ := hd v
  obtain ⟨C₂, h₂⟩ := hd (Complex.I • v)
  have hlim₁ := h₁.second_error hN hχ hg hgc hgs
  have hlim₂ := h₂.second_error hN hχ hg hgc hgs
  have hlim : Tendsto (fun n => ∫ z, u z * leviValue (e n) z v ∂complexVolume E)
      atTop (𝓝 0) := by
    have hsum := (hlim₁.add hlim₂).div_const 4
    have heq (n : ℕ) : (∫ z, u z * leviValue (e n) z v ∂complexVolume E) =
        ((∫ z, u z * secondReal (e n) z v ∂complexVolume E) +
         (∫ z, u z * secondReal (e n) z (Complex.I • v) ∂complexVolume E)) / 4 := by
      have hf : (fun z => u z * leviValue (e n) z v) =
          fun z => (u z * secondReal (e n) z v + u z * secondReal (e n) z (Complex.I • v)) / 4 := by
        funext z
        simp only [leviValue]
        ring
      rw [hf, integral_div, integral_add (hsecond (e n) (he n) (hec n) (hes n) v)
        (hsecond (e n) (he n) (hec n) (hes n) (Complex.I • v))]
    simpa only [heq, zero_add, zero_div] using hsum
  have hpos (n : ℕ) : 0 ≤ ∫ z, u z * leviValue (χ n * g) z v ∂complexVolume E := by
    apply h (χ n * g) (((hχ.1 n).1.of_le (by simp)).mul hg) hgc.mul_left
      (tsupport_mul_subset_left.trans (hχ.1 n).2.2.1)
    intro z
    exact mul_nonneg ((hχ.1 n).2.2.2 z).1 (hg0 z)
  have heq (n : ℕ) : (∫ z, u z * leviValue (χ n * g) z v ∂complexVolume E) =
      (∫ z, u z * leviValue g z v ∂complexVolume E) +
        ∫ z, u z * leviValue (e n) z v ∂complexVolume E := by
    have hfun : χ n * g = g + e n := by
      funext z
      simp [e]
    have hval (z : E) : leviValue (χ n * g) z v = leviValue g z v + leviValue (e n) z v := by
      rw [hfun]
      exact leviValue_add hg.contDiffAt (he n).contDiffAt v
    have hmul : (fun z => u z * leviValue (χ n * g) z v) =
        (fun z => u z * leviValue g z v) + (fun z => u z * leviValue (e n) z v) := by
      funext z
      simp [hval, mul_add]
    rw [hmul]
    exact integral_add' (hlevi g hg hgc hgs) (hlevi (e n) (he n) (hec n) (hes n))
  have hlim' : Tendsto (fun n => ∫ z, u z * leviValue (χ n * g) z v ∂complexVolume E)
      atTop (𝓝 (∫ z, u z * leviValue g z v ∂complexVolume E)) := by
    simpa only [heq, add_zero] using tendsto_const_nhds.add hlim
  exact ge_of_tendsto hlim' (Eventually.of_forall hpos)

end KahlerExtension
