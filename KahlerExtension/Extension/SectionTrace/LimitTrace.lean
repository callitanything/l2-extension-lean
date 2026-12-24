module

public import KahlerExtension.Extension.SectionTrace.MassTotal

/-!
# Finite mass from uniform bounds on positive tests

Pass from smooth diagonal coefficients to the actual restriction
in Lemma 7.1. Only the open part of the section is tested in the limit.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {S : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [MeasurableSpace S] [BorelSpace S] {ν : Measure S}
  [ν.IsAddHaarMeasure] {m : ℕ} {θ : S → ℝ} {c M : ℝ}

/-- Let θ ≥ 0 be a continuous function with compact support on the section and θ ≥ c > 0 on `Z`.
If continuous functions a_{n,j} ≥ 0 converge on the section through x to f_j at each point of `Z`,
and the sums over j of their integrals against θ are at most M for all n, then the sum of the f_j
has finite integral over `Z`. -/
theorem finite_mass_of_tests (ν : Measure S) [ν.IsAddHaarMeasure]
    (L : S →ₗᵢ[ℂ] E) (x : E) (Z : Set S) (hZ : MeasurableSet Z)
    (hθ : Continuous θ) (hc : HasCompactSupport θ) (h0 : ∀ z, 0 ≤ θ z)
    (hcpos : 0 < c) (hpos : ∀ z ∈ Z, c ≤ θ z)
    {f : Fin m → S → ℝ} {a : ℕ → Fin m → E → ℝ}
    (ha : ∀ n j, Continuous (a n j)) (ha0 : ∀ n j y, 0 ≤ a n j y)
    (hlim : ∀ z ∈ Z, ∀ j, Tendsto (fun n => a n j (x + L z)) atTop (𝓝 (f j z)))
    (hbound : ∀ n, (∑ j, translatedMass ν L θ (a n j) x) ≤ M) :
    (∫⁻ z in Z, ENNReal.ofReal (∑ j, f j z) ∂ν) < ⊤ := by
  let q : ℕ → S → ℝ := fun n z => ∑ j, a n j (x + L z)
  let G : ℕ → S → ℝ := fun n z => θ z * q n z
  let Q : ℕ → S → ℝ≥0∞ := fun n z => ENNReal.ofReal (q n z)
  have hqcont (n : ℕ) : Continuous (q n) := by
    dsimp [q]
    exact continuous_finsetSum _ (fun j hj => (ha n j).comp (continuous_const.add L.continuous))
  have hq0 (n : ℕ) (z : S) : 0 ≤ q n z := by
    dsimp [q]
    exact Finset.sum_nonneg (fun j hj => ha0 n j _)
  have hGi (n : ℕ) : Integrable (G n) ν :=
    (hθ.mul (hqcont n)).integrable_of_hasCompactSupport hc.mul_right
  have hGj (n : ℕ) (j : Fin m) : Integrable (fun z => θ z * a n j (x + L z)) ν :=
    (hθ.mul ((ha n j).comp (continuous_const.add L.continuous))).integrable_of_hasCompactSupport hc.mul_right
  have hGbound (n : ℕ) : (∫ z, G n z ∂ν) ≤ M := by
    have he : (∫ z, G n z ∂ν) = ∑ j, translatedMass ν L θ (a n j) x := by
      dsimp [G, q, translatedMass]
      simp only [Finset.mul_sum]
      exact integral_finsetSum _ (fun j hj => hGj n j)
    rw [he]
    exact hbound n
  have hQmeas (n : ℕ) : AEMeasurable (Q n) (ν.restrict Z) :=
    (ENNReal.measurable_ofReal.comp (hqcont n).measurable).aemeasurable
  have hQi (n : ℕ) : (∫⁻ z in Z, Q n z ∂ν) ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal M := by
    have hh : (∫⁻ z in Z, Q n z ∂ν) ≤
        ∫⁻ z in Z, ENNReal.ofReal c⁻¹ * ENNReal.ofReal (G n z) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hZ] with z hz
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hcpos.le)]
      apply ENNReal.ofReal_le_ofReal
      have hm := mul_le_mul_of_nonneg_right (hpos z hz) (hq0 n z)
      have hinv := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hcpos.le)
      have hcancel : c⁻¹ * (c * q n z) = q n z := by field_simp
      dsimp [Q, G]
      linarith
    calc
      _ ≤ _ := hh
      _ ≤ ∫⁻ z, ENNReal.ofReal c⁻¹ * ENNReal.ofReal (G n z) ∂ν :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal c⁻¹ * ENNReal.ofReal (∫ z, G n z ∂ν) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal (hGi n)
            (Filter.Eventually.of_forall fun z => mul_nonneg (h0 z) (hq0 n z))]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hGbound n)) zero_le
  have hliminf : (∫⁻ z in Z, ENNReal.ofReal (∑ j, f j z) ∂ν) ≤
      Filter.liminf (fun n => ∫⁻ z in Z, Q n z ∂ν) atTop := by
    calc
      _ ≤ ∫⁻ z in Z, Filter.liminf (fun n => Q n z) atTop ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hZ] with z hz
        have hsum : Tendsto (fun n => ∑ j, a n j (x + L z)) atTop (𝓝 (∑ j, f j z)) :=
          tendsto_finsetSum _ (fun j hj => hlim z hz j)
        have he := (ENNReal.tendsto_ofReal hsum).liminf_eq
        dsimp [Q, q]
        rw [he]
      _ ≤ _ := lintegral_liminf_le' hQmeas
  have hlimbound : Filter.liminf (fun n => ∫⁻ z in Z, Q n z ∂ν) atTop ≤
      ENNReal.ofReal c⁻¹ * ENNReal.ofReal M := by
    apply Filter.liminf_le_of_frequently_le'
    exact Filter.Frequently.of_forall hQi
  exact lt_of_le_of_lt (hliminf.trans hlimbound)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

end KahlerExtension
