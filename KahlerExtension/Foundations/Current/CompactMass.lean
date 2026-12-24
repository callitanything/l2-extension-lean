module

public import KahlerExtension.Foundations.Current.CoeffTrace

/-!
# Integrable coefficients on compact subsets

The compact set in Lemma 6.1 lies in the ambient union.
Its intersection with the smaller open set need not be compact.
-/

public section

noncomputable section

open Set MeasureTheory Topology Metric

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  {μ : Measure E} {D G : Set E} {A : E → E →L[ℂ] E} {F : Set E}

/-- Locally integrable coefficients on `G` are integrable on `F` ∩ `D` for every compact subset `F`
of `G`. The set `F` ∩ `D` need not be compact. -/
theorem HasLocalCoefficients.compact (h : HasLocalCoefficients μ D G A)
    (hk : IsCompact F) (hs : F ⊆ G) (v w : E) :
    IntegrableOn (fun z => realTwoForm (A z) v w) (F ∩ D) μ := by
  refine IsCompact.induction_on hk ?_ ?_ ?_ ?_
  · simp
  · intro s t hst ht
    exact ht.mono_set (inter_subset_inter_left D hst)
  · intro s t hs ht
    rw [union_inter_distrib_right]
    exact hs.union ht
  · intro x hx
    obtain ⟨V, hV, hxV, hcoeff⟩ := h x (hs hx)
    exact ⟨V, nhdsWithin_le_nhds (hV.mem_nhds hxV), hcoeff v w⟩

/-- If the coefficients of `A` are locally integrable on `G`, then the trace density of `A` on any
finite family of vectors is integrable on `F` ∩ `D` for every compact subset `F` of `G`. -/
theorem HasLocalCoefficients.compact_trace (h : HasLocalCoefficients μ D G A)
    (hk : IsCompact F) (hs : F ⊆ G) {m : ℕ} (b : Fin m → E) :
    IntegrableOn (fun z => traceDensity b (formValue ∘ A) z) (F ∩ D) μ := by
  have hq (v : E) : IntegrableOn (fun z => formValue (A z) v) (F ∩ D) μ := by
    have hh := (h.compact hk hs v (Complex.I • v)).const_mul (1 / 2 : ℝ)
    simp only [realTwoForm_j] at hh
    have he : (fun z => (1 / 2 : ℝ) * (2 * formValue (A z) v)) =
        (fun z => formValue (A z) v) := by funext z; ring
    rwa [he] at hh
  have hsum : IntegrableOn (fun z => ∑ j, formValue (A z) (b j)) (F ∩ D) μ :=
    integrable_finsetSum _ (fun j _ => hq (b j))
  change Integrable (fun z => (2 ^ m * ((m - 1).factorial : ℝ)) * ∑ j, formValue (A z) (b j)) (μ.restrict (F ∩ D))
  exact hsum.const_mul _

end KahlerExtension
