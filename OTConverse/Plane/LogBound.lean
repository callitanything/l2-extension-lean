module

public import OTConverse.Plane.Kernel
public import KahlerExtension.Foundations.ExtensionEstimate

/-!
# From bounded truncated logarithmic potentials to local square integrability

A direct proof of the analytic estimate in Lemma 3.1 of the converse theorem.
Tonelli's theorem introduces two independent integration variables. We keep a positive
regularization parameter until after integrating the logarithmic bound. In particular,
no assumption on the measure of the diagonal is needed.
-/

public section

noncomputable section

open Set Filter Topology Metric MeasureTheory KahlerExtension
open scoped ENNReal

namespace OTConverse

variable {K : Set ℂ} {μ : Measure K} [IsProbabilityMeasure μ] {C R δ : ℝ}

private theorem logAverage_le (hK : IsCompact K)
    (hμ : ∀ a : K, ∀ δ : ℝ, 0 < δ → -C ≤ ∫ b : K, Real.log (max δ (dist (a : ℂ) (b : ℂ))) ∂μ)
    (hδ : 0 < δ) (hδR : δ ≤ R) (hR : ∀ a b : K, dist (a : ℂ) (b : ℂ) ≤ R) (a : K) :
    (∫⁻ b : K, ENNReal.ofReal (12 * (complexVolume ℂ).real (ball 0 1) *
      (Real.log (2 * R) - Real.log (max δ (dist (a : ℂ) (b : ℂ))))) ∂μ) ≤
      ENNReal.ofReal (12 * (complexVolume ℂ).real (ball 0 1) * (Real.log (2 * R) + C)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g (b : K) := Real.log (max δ (dist (a : ℂ) (b : ℂ)))
  have hg : Continuous g := by
    unfold g
    apply Continuous.log
    · fun_prop
    · exact fun b => (lt_of_lt_of_le hδ (le_max_left _ _)).ne'
  have hi : Integrable g μ := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A := 12 * (complexVolume ℂ).real (ball 0 1)
  have hA : 0 ≤ A := by unfold A; positivity
  have hbound (b : K) : g b ≤ Real.log (2 * R) := by
    apply Real.log_le_log (lt_of_lt_of_le hδ (le_max_left _ _))
    exact le_trans (max_le hδR (hR a b)) (by linarith)
  have hn : 0 ≤ᵐ[μ] fun b => A * (Real.log (2 * R) - g b) :=
    .of_forall fun b => mul_nonneg hA (sub_nonneg.mpr (hbound b))
  have hi' : Integrable (fun b => A * (Real.log (2 * R) - g b)) μ :=
    ((integrable_const (μ := μ) (Real.log (2 * R))).sub hi).const_mul A
  rw [← ofReal_integral_eq_lintegral_ofReal hi' hn]
  apply ENNReal.ofReal_le_ofReal
  simp only [integral_const_mul, integral_sub (integrable_const _) hi,
    integral_const, probReal_univ, one_smul]
  apply mul_le_mul_of_nonneg_left _ hA
  have hh : -C ≤ ∫ b, g b ∂μ := hμ a δ hδ
  linarith

private def pairKernel (δ : ℝ) (p : K × K) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((dist z p.1.val + δ)⁻¹) * ENNReal.ofReal ((dist z p.2.val + δ)⁻¹)

private theorem pairKernel_measurable (δ : ℝ) :
    Measurable (Function.uncurry (pairKernel (K := K) δ)) := by
  unfold pairKernel Function.uncurry
  fun_prop

private theorem pairKernel_bound (hK : IsCompact K)
    (hμ : ∀ a : K, ∀ δ : ℝ, 0 < δ → -C ≤ ∫ b : K, Real.log (max δ (dist (a : ℂ) (b : ℂ))) ∂μ)
    (hδ : 0 < δ) (hδR : δ ≤ R) (hR : ∀ a b : K, dist (a : ℂ) (b : ℂ) ≤ R)
    {U : Set ℂ} (hU : ∀ a : K, U ⊆ ball a.val R) :
    (∫⁻ t, Function.uncurry (pairKernel (K := K) δ) t
        ∂(μ.prod μ).prod ((complexVolume ℂ).restrict U)) ≤
      ENNReal.ofReal (12 * (complexVolume ℂ).real (ball 0 1) * (Real.log (2 * R) + C)) := by
  rw [lintegral_prod _ (pairKernel_measurable (K := K) δ).aemeasurable]
  simp only [Function.uncurry_apply_pair]
  rw [lintegral_prod _ ((pairKernel_measurable (K := K) δ).lintegral_prod_right
    (ν := (complexVolume ℂ).restrict U)).aemeasurable]
  refine le_trans (lintegral_mono fun a => le_trans (lintegral_mono fun b =>
    reciprocal_product_le hδ hδR (hU a) (hU b) (hR a b))
      (logAverage_le hK hμ hδ hδR hR a)) ?_
  simp

private theorem pairKernel_limit (t : (K × K) × ℂ) :
    Function.uncurry (pairKernel 0) t ≤
      liminf (fun δ => Function.uncurry (pairKernel δ) t) (𝓝[>] (0 : ℝ)) := by
  rcases t with ⟨⟨a, b⟩, z⟩
  by_cases ha : z = a.val
  · simp [pairKernel, ha]
  by_cases hb : z = b.val
  · simp [pairKernel, hb]
  have h (c : K) (hc : z ≠ c.val) :
      Tendsto (fun δ : ℝ => ENNReal.ofReal ((dist z c.val + δ)⁻¹)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal ((dist z c.val + 0)⁻¹))) :=
    ENNReal.tendsto_ofReal ((tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)).inv₀
      (by simpa using (dist_ne_zero.mpr hc)))
  have ht := (ENNReal.tendsto_mul (Or.inr ENNReal.ofReal_ne_top)
    (Or.inr ENNReal.ofReal_ne_top)).comp ((h a ha).prodMk_nhds (h b hb))
  exact ht.liminf_eq.ge

private theorem pairKernel_integrable (hK : IsCompact K)
    (hμ : ∀ a : K, ∀ δ : ℝ, 0 < δ → -C ≤ ∫ b : K, Real.log (max δ (dist (a : ℂ) (b : ℂ))) ∂μ)
    {U : Set ℂ} (hU : Bornology.IsBounded U) :
    (∫⁻ t, Function.uncurry (pairKernel (K := K) 0) t
      ∂(μ.prod μ).prod ((complexVolume ℂ).restrict U)) < ∞ := by
  obtain ⟨r, hr⟩ := Metric.isBounded_iff.mp (hU.union hK.isBounded)
  let R := max r 1 + 1
  have hrR : r < R := (le_max_left r 1).trans_lt (lt_add_one _)
  have hR : 0 < R := by unfold R; linarith [le_max_right r 1]
  have ha : ∀ a b : K, dist (a : ℂ) (b : ℂ) ≤ R :=
    fun a b => (hr (Or.inr a.property) (Or.inr b.property)).trans hrR.le
  have hb : ∀ a : K, U ⊆ ball a.val R :=
    fun a _ hx => (hr (Or.inl hx) (Or.inr a.property)).trans_lt hrR
  refine lt_of_le_of_lt ((lintegral_mono pairKernel_limit).trans
    (lintegral_liminf_le (fun δ => pairKernel_measurable (K := K) δ))) ?_
  refine lt_of_le_of_lt (b := ENNReal.ofReal (12 * (complexVolume ℂ).real (ball 0 1) *
    (Real.log (2 * R) + C))) ?_ ENNReal.ofReal_lt_top
  refine liminf_le_of_le (h := ?_)
  intro d h
  obtain ⟨δ, hd, hδ, hδR⟩ :=
    (h.and ((eventually_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hR)))).exists
  exact hd.trans (pairKernel_bound hK hμ hδ (le_of_lt hδR) ha hb)

/-- The Cauchy transform of a probability with uniformly bounded truncated negative
logarithmic potential on its compact support has finite square integral on every bounded set. -/
theorem cauchy_square_integral (hK : IsCompact K)
    (hμ : ∀ a : K, ∀ δ : ℝ, 0 < δ → -C ≤ ∫ b : K, Real.log (max δ (dist (a : ℂ) (b : ℂ))) ∂μ)
    {U : Set ℂ} (hU : Bornology.IsBounded U) :
    weightedIntegral (complexVolume ℂ) U (fun z => ∫ a : K, (z - a.val)⁻¹ ∂μ) (fun _ => 0) < ∞ := by
  have hi := pairKernel_integrable hK hμ hU
  rw [lintegral_prod_symm _ (pairKernel_measurable 0).aemeasurable] at hi
  refine lt_of_le_of_lt (lintegral_mono ?_) hi
  intro z
  let f (a : K) := (z - a.val)⁻¹
  have hm : Measurable (fun a : K => ENNReal.ofReal ‖f a‖) := by unfold f; fun_prop
  have hle := (ENNReal.ofReal_le_ofReal (norm_integral_le_lintegral_norm (μ := μ) f)).trans
    ENNReal.ofReal_toReal_le
  change weightedDensity (∫ a, f a ∂μ) 0 ≤ _
  rw [weightedDensity, neg_zero, EReal.exp_zero, mul_one, ENNReal.ofReal_pow (norm_nonneg _)]
  refine (pow_le_pow_left hle 2).trans ?_
  rw [pow_two, ← lintegral_prod_mul hm.aemeasurable hm.aemeasurable]
  simp [f, pairKernel, dist_eq_norm]

end OTConverse
