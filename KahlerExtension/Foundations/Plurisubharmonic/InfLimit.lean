module

public import KahlerExtension.Foundations.Plurisubharmonic.Decreasing

/-!
# An infimum realized by a pointwise limit

For Lemma 3.4(b), the averages have a common upper bound and
converge to their infimum. Monotonicity of the averages is unnecessary.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} {ψ : E → EReal}

/-- Let `f n` be plurisubharmonic functions on `U` with a common real upper bound, all lying above
`ψ` on `U` and converging pointwise to `ψ` there. Then `ψ` is plurisubharmonic on `U`. The
sequence need not be monotone. -/
theorem isPSHOn_of_inf_limit {f : ℕ → E → EReal} (hf : ∀ n, IsPSHOn (f n) U)
    (hb : ∃ M : ℝ, ∀ n, ∀ z ∈ U, f n z ≤ (M : EReal))
    (hle : ∀ z ∈ U, ∀ n, ψ z ≤ f n z)
    (hlim : ∀ z ∈ U, Tendsto (fun n => f n z) atTop (𝓝 (ψ z))) :
    IsPSHOn ψ U := by
  have husc : UpperSemicontinuousOn ψ U := by
    intro z hz
    change UpperSemicontinuousWithinAt ψ U z
    rw [upperSemicontinuousWithinAt_iff]
    intro t ht
    have hev : ∀ᶠ n in atTop, f n z < t := (hlim z hz).eventually (Iio_mem_nhds ht)
    obtain ⟨n, hn⟩ := hev.exists
    have hnear := (upperSemicontinuousWithinAt_iff.mp ((hf n).1 z hz)) t hn
    filter_upwards [hnear, self_mem_nhdsWithin] with y hy hyU
    exact lt_of_le_of_lt (hle y hyU n) hy
  have htop : ∀ z ∈ U, ψ z < ⊤ := fun z hz => (hle z hz 0).trans_lt ((hf 0).2.1 z hz)
  apply isPSHOn_of_large_bound husc htop
  intro x v hd
  obtain ⟨M₀, hM₀⟩ := hb
  filter_upwards [eventually_ge_atTop M₀] with M hM
  have hMb (n : ℕ) (a : ℂ) (ha : ‖a‖ ≤ 1) : f n (x + a • v) ≤ (M : EReal) :=
    (hM₀ n _ (hd a ha)).trans (by exact_mod_cast hM)
  have hmeas (n : ℕ) : AEMeasurable
      (fun a : Circle => deficit M (f n) (x + (a : ℂ) • v)) circleLaw := by
    have hc : Continuous (fun a : Circle => x + (a : ℂ) • v) := by fun_prop
    have hus : UpperSemicontinuous (fun a : Circle => f n (x + (a : ℂ) • v)) := by
      apply upperSemicontinuousOn_univ_iff.mp
      exact (hf n).1.comp hc.continuousOn (fun a _ => hd a (by simp))
    exact (measurable_ereal_toENNReal.comp (measurable_const.sub hus.measurable)).aemeasurable
  have hdef (z : E) (hz : z ∈ U) : Tendsto (fun n => deficit M (f n) z) atTop (𝓝 (deficit M ψ z)) := by
    have hn : Tendsto (fun n => -f n z) atTop (𝓝 (-ψ z)) :=
      (continuous_neg.tendsto (ψ z)).comp (hlim z hz)
    have hca : ContinuousAt (fun p : EReal × EReal => p.1 + p.2) ((M : EReal), -ψ z) :=
      EReal.continuousAt_add (Or.inl (EReal.coe_ne_top M)) (Or.inl (EReal.coe_ne_bot M))
    have hpairs : Tendsto (fun n : ℕ => ((M : EReal), -f n z)) atTop
        (𝓝 ((M : EReal), -ψ z)) := by
      simpa only [nhds_prod_eq] using
        (show Tendsto (fun _ : ℕ => (M : EReal)) atTop (𝓝 (M : EReal)) from tendsto_const_nhds).prodMk hn
    have ha : Tendsto (fun n => (M : EReal) + -f n z) atTop (𝓝 ((M : EReal) + -ψ z)) := by
      simpa only [Function.comp_def] using hca.tendsto.comp hpairs
    exact EReal.continuous_toENNReal.continuousAt.tendsto.comp ha
  calc
    (∫⁻ a : Circle, deficit M ψ (x + (a : ℂ) • v) ∂circleLaw) =
        ∫⁻ a : Circle, Filter.liminf (fun n => deficit M (f n) (x + (a : ℂ) • v)) atTop ∂circleLaw := by
      apply lintegral_congr
      intro a
      rw [(hdef _ (hd a (by simp))).liminf_eq]
    _ ≤ Filter.liminf (fun n => ∫⁻ a : Circle, deficit M (f n) (x + (a : ℂ) • v) ∂circleLaw) atTop :=
      lintegral_liminf_le' hmeas
    _ ≤ deficit M ψ x := by
      apply Filter.liminf_le_of_frequently_le'
      apply Filter.Frequently.of_forall
      intro n
      have hh := (hf n).2.2 x v hd M (hMb n)
      have hx : x ∈ U := by simpa using hd 0 (by simp)
      apply hh.trans
      unfold deficit
      exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (hle x hx n))

end KahlerExtension
