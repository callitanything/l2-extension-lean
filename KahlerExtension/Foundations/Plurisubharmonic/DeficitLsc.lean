module

public import KahlerExtension.Foundations.Plurisubharmonic.Deficit
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Lower semicontinuity and comparisons of deficits

The local-to-global argument in Lemma 5.2 and the uniqueness of the
weight in Theorem 1.2(c) use only nonnegative extended integrals.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

/-- For extended reals `a < b ≤ M` with `M` real, the deficit of `b` from `M` is strictly less
than the deficit of `a` from `M`. -/
theorem deficit_lt_deficit {a b : EReal} {M : ℝ} (h : a < b) (hb : b ≤ M) :
    ((M : EReal) - b).toENNReal < ((M : EReal) - a).toENNReal := by
  apply EReal.toENNReal_lt_toENNReal
  · exact (EReal.sub_nonneg (Or.inl (EReal.coe_ne_top M)) (Or.inl (EReal.coe_ne_bot M))).2 hb
  · have hneg : -b < -a := EReal.neg_lt_neg_iff.mpr h
    have hadd := EReal.sub_lt_sub_of_lt_of_le hneg (le_refl (-(M : EReal)))
      (by simp) (by simp)
    simpa [sub_eq_add_neg, add_comm] using hadd

variable {E : Type*} [TopologicalSpace E] {D : Set E} {ψ : E → EReal}

/-- If `ψ` is upper semicontinuous on an open set `D`, then its deficit from `M`, extended by zero
outside `D`, is lower semicontinuous on the whole space. -/
theorem lowerSemicontinuous_localDeficit (hD : IsOpen D)
    (hψ : UpperSemicontinuousOn ψ D) (M : ℝ) :
    LowerSemicontinuous (localDeficit D M ψ) := by
  have hc : Continuous (fun t : EReal => ((M : EReal) - t).toENNReal) := by
    apply EReal.continuous_toENNReal.comp
    apply continuous_iff_continuousAt.mpr
    intro t
    have ha := EReal.continuousAt_add (p := ((M : EReal), -t))
      (Or.inl (EReal.coe_ne_top M)) (Or.inl (EReal.coe_ne_bot M))
    have hpair : ContinuousAt (fun s : EReal => ((M : EReal), -s)) t :=
      continuousAt_const.prodMk continuous_neg.continuousAt
    change ContinuousAt (fun s : EReal => (M : EReal) + -s) t
    exact ContinuousAt.comp (f := fun s : EReal => ((M : EReal), -s)) (x := t) ha hpair
  have hant : Antitone (fun t : EReal => ((M : EReal) - t).toENNReal) := by
    intro a b hab
    exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl hab)
  have hl : LowerSemicontinuousOn (deficit M ψ) D := by
    exact hc.comp_upperSemicontinuousOn_antitone hψ hant
  intro x c hcx
  by_cases hx : x ∈ D
  · have hd : deficit M ψ x = localDeficit D M ψ x := by simp [localDeficit, hx]
    have hlocal := hl x hx c (by change c < deficit M ψ x; rw [hd]; exact hcx)
    have hn : D ∈ 𝓝 x := hD.mem_nhds hx
    have hlocal' : ∀ᶠ y in 𝓝 x, c < deficit M ψ y := by
      rw [hD.nhdsWithin_eq hx] at hlocal
      exact hlocal
    filter_upwards [hn, hlocal'] with y hy hyc
    simpa [localDeficit, hy] using hyc
  · have hc0 : c < 0 := by
      simpa only [localDeficit, indicator_of_notMem hx] using hcx
    exact Filter.Eventually.of_forall (fun y => lt_of_lt_of_le hc0 (zero_le : 0 ≤ localDeficit D M ψ y))

end KahlerExtension
