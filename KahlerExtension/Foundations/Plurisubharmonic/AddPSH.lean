module

public import KahlerExtension.Foundations.Plurisubharmonic.MeanBound
public import KahlerExtension.Foundations.Plurisubharmonic.UpperCompact

/-!
# Addition of plurisubharmonic functions

On a fixed disc, split the bound between the two summands
before adding their deficits. Used in the countable union step
of Lemma 6.1.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set E} {ψ φ : E → EReal}

/-- For extended reals `a ≤ M` and `b ≤ N` with `M` and `N` real, the deficit of `a + b` from
`M + N` is the sum of the deficits of `a` from `M` and of `b` from `N`. The values `a` and `b` may
be `-∞`. -/
theorem deficit_add_pair {M N : ℝ} {a b : EReal} (ha : a ≤ M) (hb : b ≤ N) :
    (((M + N : ℝ) : EReal) - (a + b)).toENNReal =
      ((M : EReal) - a).toENNReal + ((N : EReal) - b).toENNReal := by
  cases a with
  | bot => cases b <;> simp_all
  | top => simp at ha
  | coe a =>
    cases b with
    | bot => simp
    | top => simp at hb
    | coe b =>
      have ha' : a ≤ M := by exact_mod_cast ha
      have hb' : b ≤ N := by exact_mod_cast hb
      simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.real_coe_toENNReal]
      rw [show M + N - (a + b) = (M - a) + (N - b) by ring]
      exact ENNReal.ofReal_add (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')

/-- The sum of two plurisubharmonic functions on `U` is plurisubharmonic on `U`. -/
theorem IsPSHOn.add (hψ : IsPSHOn ψ U) (hφ : IsPSHOn φ U) :
    IsPSHOn (fun z => ψ z + φ z) U := by
  apply isPSHOn_of_large_bound
  · apply hψ.1.add' hφ.1
    intro z hz
    exact EReal.continuousAt_add (Or.inl (ne_of_lt (hψ.2.1 z hz)))
      (Or.inr (ne_of_lt (hφ.2.1 z hz)))
  · intro z hz
    exact EReal.add_lt_top (ne_of_lt (hψ.2.1 z hz)) (ne_of_lt (hφ.2.1 z hz))
  · intro x v hd
    let A : Set E := (fun a : ℂ => x + a • v) '' closedBall 0 1
    have hdisc : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
    have hA : IsCompact A := hdisc.image (by fun_prop)
    have hAU : A ⊆ U := by
      rintro z ⟨a, ha, rfl⟩
      apply hd a
      simpa only [mem_closedBall, dist_zero_right] using ha
    obtain ⟨M₁, _, hM₁⟩ := hψ.compact_bound hA hAU
    obtain ⟨M₂, _, hM₂⟩ := hφ.compact_bound hA hAU
    filter_upwards [eventually_ge_atTop (M₁ + M₂)] with M hM
    have hbound₁ (a : ℂ) (ha : ‖a‖ ≤ 1) : ψ (x + a • v) ≤ (M₁ : EReal) :=
      hM₁ _ ⟨a, by simpa only [mem_closedBall, dist_zero_right] using ha, rfl⟩
    have hbound₂ (a : ℂ) (ha : ‖a‖ ≤ 1) : φ (x + a • v) ≤ ((M - M₁ : ℝ) : EReal) := by
      apply (hM₂ _ ⟨a, by simpa only [mem_closedBall, dist_zero_right] using ha, rfl⟩).trans
      exact_mod_cast (show M₂ ≤ M - M₁ by linarith)
    have hi₁ := hψ.2.2 x v hd M₁ hbound₁
    have hi₂ := hφ.2.2 x v hd (M - M₁) hbound₂
    have hmeas : Measurable (fun b : Circle => deficit M₁ ψ (x + (b : ℂ) • v)) := by
      let : MeasurableSpace E := borel E
      let : BorelSpace E := ⟨rfl⟩
      let f : Circle → U := fun b => ⟨x + (b : ℂ) • v, hd b (by simp)⟩
      have hf : Continuous f := by
        apply Continuous.subtype_mk
        fun_prop
      have hm : Measurable (fun z : U => ψ z) :=
        (upperSemicontinuous_restrict_iff.mpr hψ.1).measurable
      have hcomp : Measurable (fun b : Circle => ψ (x + (b : ℂ) • v)) := hm.comp hf.measurable
      exact measurable_ereal_toENNReal.comp (measurable_const.sub hcomp)
    have heq (a : ℂ) (ha : ‖a‖ ≤ 1) :
        deficit M (fun z => ψ z + φ z) (x + a • v) =
          deficit M₁ ψ (x + a • v) + deficit (M - M₁) φ (x + a • v) := by
      unfold deficit
      have hh := deficit_add_pair (hbound₁ a ha) (hbound₂ a ha)
      have he : M₁ + (M - M₁) = M := by ring
      simpa only [he] using hh
    have heqfun : (fun b : Circle => deficit M (fun z => ψ z + φ z) (x + (b : ℂ) • v)) =
        (fun b : Circle => deficit M₁ ψ (x + (b : ℂ) • v) +
          deficit (M - M₁) φ (x + (b : ℂ) • v)) := by
      funext b
      exact heq b (by simp)
    have heq0 : deficit M (fun z => ψ z + φ z) x =
        deficit M₁ ψ x + deficit (M - M₁) φ x := by
      simpa using heq 0 (by simp)
    rw [heqfun, lintegral_add_left hmeas, heq0]
    exact add_le_add hi₁ hi₂

end KahlerExtension
