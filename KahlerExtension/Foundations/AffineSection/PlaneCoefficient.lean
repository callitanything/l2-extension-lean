module

public import KahlerExtension.Foundations.AffineSection.PlaneTrace
public import KahlerExtension.Foundations.Current.CompactMass

/-!
# The restriction trace controls every tangent direction

In Lemma 6.2 the trace is first bounded on a compact subset
of the ambient domain. On the original domain, control of that trace
on a plane gives integrability for every vector in the plane.
-/

public section

noncomputable section

open Set MeasureTheory Topology
open scoped InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  {μ : Measure E} {D U G : Set E} {A : E → E →L[ℂ] E}
  [FiniteDimensional ℂ E] {P : Submodule ℂ E} {K : Set E}

/-- If the coefficients of `A` are locally integrable on `G`, then the trace density of `A` along a
complex subspace `P` is integrable on `K` ∩ `D` for every compact subset `K` of `G`. -/
theorem HasLocalCoefficients.compact_planeTrace (h : HasLocalCoefficients μ D G A)
    (hk : IsCompact K) (hs : K ⊆ G) (P : Submodule ℂ E) :
    IntegrableOn (planeTrace A P) (K ∩ D) μ := by
  exact h.compact_trace hk hs (fun i => ((stdOrthonormalBasis ℂ P i) : E))

omit [MeasurableSpace E] in
/-- For a nonnegative form the value in a direction `v` of the subspace `P` is at most ‖v‖² times
the trace density along `P`. -/
theorem formValue_le_planeTrace {z : E} (hp : ∀ v, 0 ≤ formValue (A z) v)
    (P : Submodule ℂ E) (v : P) :
    formValue (A z) (v : E) ≤ ‖v‖ ^ 2 * planeTrace A P z := by
  let b := stdOrthonormalBasis ℂ P
  let Q := sectionForm z P.subtypeₗᵢ A 0
  have hQ (w : P) : 0 ≤ formValue Q w := by
    simpa [Q, sectionForm_apply, sectionMap] using hp (w : E)
  have hbound := formValue_le_trace b hQ v
  have hv : formValue Q v = formValue (A z) (v : E) := by
    simp [Q, sectionForm_apply, sectionMap]
  have hsum : ∑ j, formValue Q (b j) = ∑ j, formValue (A z) ((b j : P) : E) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Q, sectionForm_apply, sectionMap]
  rw [hv, hsum] at hbound
  have hsum0 : 0 ≤ ∑ j, formValue (A z) ((b j : P) : E) :=
    Finset.sum_nonneg (fun j _ => hp _)
  have hc : 1 ≤ (2 : ℝ) ^ (Module.finrank ℂ P) * (((Module.finrank ℂ P) - 1).factorial : ℝ) := by
    have hf : (1 : ℝ) ≤ (((Module.finrank ℂ P) - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have ht : (1 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank ℂ P) := one_le_pow₀ (by norm_num)
    nlinarith
  change formValue (A z) (v : E) ≤ ‖v‖ ^ 2 *
    ((2 : ℝ) ^ (Module.finrank ℂ P) * (((Module.finrank ℂ P) - 1).factorial : ℝ) *
      ∑ j, formValue (A z) ((b j : P) : E))
  have htr : (∑ j, formValue (A z) ((b j : P) : E)) ≤
      (2 : ℝ) ^ (Module.finrank ℂ P) * (((Module.finrank ℂ P) - 1).factorial : ℝ) *
      ∑ j, formValue (A z) ((b j : P) : E) := by nlinarith
  exact hbound.trans (mul_le_mul_of_nonneg_left htr (sq_nonneg _))

variable [BorelSpace E]

/-- Let `A` be continuous and nonnegative on the open set `D`. If the trace density along `P` has
finite integral over `U` ∩ `D`, then `formValue (A z) v` is integrable on `U` ∩ `D` for every `v` in
`P`. -/
theorem integrableOn_of_planeTrace (hD : IsOpen D) (hU : IsOpen U)
    (hA : ContinuousOn A D) (hp : ∀ z ∈ D, ∀ v, 0 ≤ formValue (A z) v)
    (hm : (∫⁻ z in U ∩ D, ENNReal.ofReal (planeTrace A P z) ∂μ) < ∞)
    {v : E} (hv : v ∈ P) : IntegrableOn (fun z => formValue (A z) v) (U ∩ D) μ := by
  have hset : MeasurableSet (U ∩ D) := hU.measurableSet.inter hD.measurableSet
  have hq : ContinuousOn (fun z => formValue (A z) v) (U ∩ D) := by
    have ha : ContinuousOn (fun z => A z v) (U ∩ D) :=
      (hA.mono inter_subset_right).clm_apply continuousOn_const
    have hi : ContinuousOn (fun z => inner ℂ v (A z v)) (U ∩ D) := continuousOn_const.inner ha
    exact hi.re
  have htrace : ContinuousOn (planeTrace A P) (U ∩ D) :=
    (planeTrace_continuousOn hA P).mono inter_subset_right
  have hnon : ∀ᵐ z ∂μ.restrict (U ∩ D), 0 ≤ planeTrace A P z := by
    filter_upwards [ae_restrict_mem hset] with z hz
    exact planeTrace_nonneg hp P hz.2
  have hint : IntegrableOn (planeTrace A P) (U ∩ D) μ :=
    ⟨htrace.aestronglyMeasurable hset, (hasFiniteIntegral_iff_ofReal hnon).2 hm⟩
  apply (hint.const_mul (‖v‖ ^ 2)).mono' (hq.aestronglyMeasurable hset)
  filter_upwards [ae_restrict_mem hset] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (hp z hz.2 v)]
  exact formValue_le_planeTrace (hp z hz.2) P ⟨v, hv⟩

end KahlerExtension
