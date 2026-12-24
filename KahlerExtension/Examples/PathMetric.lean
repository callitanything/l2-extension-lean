module

public import KahlerExtension.Cutoffs.KahlerDomain
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The path metric of a form and a criterion for completeness

The main theorems assume that the path distance of the form is a complete metric. This module
derives the assumption from conditions that can be checked at the points of the domain.

* `exists_isFormDistance`: on a connected open set `D` with a continuous field `A` whose speed
  √(2 `formValue (A z) v`) is at least |v|, the infimum of the lengths of the C¹ paths in `D` is a
  metric that induces the topology of `D`.
* `IsFormDistance.completeSpace_of_exhaustion`: this metric is complete if `D` has a C¹
  function with compact sublevel sets whose derivative is bounded by a multiple of the speed.
* `IsBoundedCompleteKahlerDomain.of_exhaustion`: the resulting criterion for the hypotheses of
  the main theorems.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff

namespace KahlerExtension

universe u v

section Costs

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : Type v} [MetricSpace M] {e : M → E} {A : E → E →L[ℂ] E}

private theorem sqrt_formValue_smul (T : E →L[ℂ] E) (v : E) {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (2 * formValue T (c • v)) = c * Real.sqrt (2 * formValue T v) := by
  rw [← Complex.coe_smul, formValue_smul, Complex.normSq_ofReal,
    show 2 * (c * c * formValue T v) = c ^ 2 * (2 * formValue T v) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private theorem continuousOn_speed (he : Continuous e) (hA : ContinuousOn A (range e))
    {s : Set ℝ} {γ : ℝ → M} {v : ℝ → E} (hγ : ContinuousOn γ s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t => Real.sqrt (2 * formValue (A (e (γ t))) (v t))) s := by
  have ha : ContinuousOn (fun t => A (e (γ t))) s :=
    hA.comp (he.comp_continuousOn hγ) fun t _ => mem_range_self (γ t)
  have hi : ContinuousOn (fun t => inner ℂ (v t) (A (e (γ t)) (v t))) s :=
    hv.inner (ha.clm_apply hv)
  exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hi)).sqrt

/-- The lengths of the C¹ paths from x to y are the lengths of the C¹ paths from y to x. -/
theorem pathCosts_comm (e : M → E) (A : E → E →L[ℂ] E) (x y : M) :
    pathCosts e A x y = pathCosts e A y x := by
  have key : ∀ x y : M, pathCosts e A x y ⊆ pathCosts e A y x := by
    rintro x y _ ⟨a, b, γ, v, hab, rfl, rfl, hγ, hv, hd, rfl⟩
    have hm : MapsTo (fun t : ℝ => -t) (Icc (-b) (-a)) (Icc a b) := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨-b, -a, fun t => γ (-t), fun t => -v (-t), by linarith, by simp, by simp,
      hγ.comp continuous_neg.continuousOn hm, (hv.comp continuous_neg.continuousOn hm).neg,
      fun t ht => ?_, ?_⟩
    · simpa [Function.comp_def] using
        (hd (-t) (hm ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hm
    · have h : ∀ (T : E →L[ℂ] E) (w : E), formValue T (-w) = formValue T w := fun T w => by
        simp [formValue]
      simp_rw [h]
      rw [intervalIntegral.integral_comp_neg
        (fun t => Real.sqrt (2 * formValue (A (e (γ t))) (v t)))]
      simp
  exact (key x y).antisymm (key y x)

/-- Every length is attained by a path on a given unit interval whose velocity vanishes at both
ends. -/
private theorem exists_path_of_mem_pathCosts (he : Continuous e) (hA : ContinuousOn A (range e))
    {x y : M} {L c d : ℝ} (hL : L ∈ pathCosts e A x y) (hcd : d = c + 1) :
    ∃ (γ : ℝ → M) (v : ℝ → E), γ c = x ∧ γ d = y ∧ v c = 0 ∧ v d = 0 ∧
      ContinuousOn γ (Icc c d) ∧ ContinuousOn v (Icc c d) ∧
      (∀ t ∈ Icc c d, HasDerivWithinAt (e ∘ γ) (v t) (Icc c d) t) ∧
      ∫ t in c..d, Real.sqrt (2 * formValue (A (e (γ t))) (v t)) = L := by
  obtain ⟨a, b, γ, v, hab, rfl, rfl, hγ, hv, hd, rfl⟩ := hL
  subst hcd
  let f : ℝ → ℝ := fun t => a + (b - a) * (3 * (t - c) ^ 2 - 2 * (t - c) ^ 3)
  let f' : ℝ → ℝ := fun t => (b - a) * (6 * (t - c) - 6 * (t - c) ^ 2)
  have hf : ∀ t, HasDerivAt f (f' t) t := fun t => by
    have h := (hasDerivAt_id t).sub_const c
    refine ((((h.pow 2).const_mul 3).sub ((h.pow 3).const_mul 2)).const_mul
      (b - a)).const_add a |>.congr_deriv ?_
    simp only [f', id]; push_cast; ring
  have hf' : Continuous f' := by fun_prop
  have hfc : f c = a := by simp [f]
  have hfd : f (c + 1) = b := by simp [f]; ring
  have hm : MapsTo f (Icc c (c + 1)) (Icc a b) := fun t ht => by
    have h1 : 0 ≤ t - c := by linarith [ht.1]
    have h2 : 0 ≤ 1 - (t - c) := by linarith [ht.2]
    have h3 : 0 ≤ 3 * (t - c) ^ 2 - 2 * (t - c) ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (t - c)) (by linarith : 0 ≤ 3 - 2 * (t - c))]
    have h4 : 3 * (t - c) ^ 2 - 2 * (t - c) ^ 3 ≤ 1 := by
      nlinarith [mul_nonneg (sq_nonneg (1 - (t - c))) (by linarith : 0 ≤ 1 + 2 * (t - c))]
    constructor <;> simp only [f] <;> nlinarith
  have hp : ∀ t ∈ Icc c (c + 1), 0 ≤ f' t := fun t ht =>
    mul_nonneg (by linarith) (by nlinarith [ht.1, ht.2])
  have hcd : c ≤ c + 1 := by linarith
  have hfcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  refine ⟨γ ∘ f, fun t => f' t • v (f t), by simp [hfc], by simp [hfd], by simp [f'], by simp [f'],
    hγ.comp hfcont.continuousOn hm, hf'.continuousOn.smul (hv.comp hfcont.continuousOn hm),
    fun t ht => (hd (f t) (hm ht)).scomp t (hf t).hasDerivWithinAt hm, ?_⟩
  have key := intervalIntegral.integral_comp_mul_deriv'' (a := c) (b := c + 1) (f := f) (f' := f')
    (g := fun t => Real.sqrt (2 * formValue (A (e (γ t))) (v t))) hfcont.continuousOn
    (fun t _ => (hf t).hasDerivWithinAt) hf'.continuousOn
    (by rw [uIcc_of_le hcd]; exact (continuousOn_speed he hA hγ hv).mono hm.image_subset)
  rw [hfc, hfd] at key
  rw [← key]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hcd] at ht
  simp only [Function.comp]
  rw [sqrt_formValue_smul _ _ (hp t ht), mul_comm]

/-- The sum of the length of a C¹ path from x to y and the length of a C¹ path from y to z is the
length of a C¹ path from x to z. -/
theorem add_mem_pathCosts (he : Continuous e) (hA : ContinuousOn A (range e)) {x y z : M}
    {L K : ℝ} (hL : L ∈ pathCosts e A x y) (hK : K ∈ pathCosts e A y z) :
    L + K ∈ pathCosts e A x z := by
  -- Both velocities vanish at the common endpoint, so the join of the two paths is C¹.
  obtain ⟨γ₁, v₁, ha₁, hb₁, -, hv₁, hγ₁, hc₁, hd₁, rfl⟩ :=
    exists_path_of_mem_pathCosts he hA hL (c := 0) (d := 1) (by norm_num)
  obtain ⟨γ₂, v₂, ha₂, hb₂, hv₂, -, hγ₂, hc₂, hd₂, rfl⟩ :=
    exists_path_of_mem_pathCosts he hA hK (c := 1) (d := 2) (by norm_num)
  let γ : ℝ → M := fun t => if t ≤ 1 then γ₁ t else γ₂ t
  let v : ℝ → E := fun t => if t ≤ 1 then v₁ t else v₂ t
  have eγ₁ : EqOn γ γ₁ (Icc 0 1) := fun t ht => by simp [γ, ht.2]
  have ev₁ : EqOn v v₁ (Icc 0 1) := fun t ht => by simp [v, ht.2]
  have eγ₂ : EqOn γ γ₂ (Icc 1 2) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    · simp [γ, hb₁, ha₂]
    · simp [γ, not_le.mpr h]
  have ev₂ : EqOn v v₂ (Icc 1 2) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    · simp [v, hv₁, hv₂]
    · simp [v, not_le.mpr h]
  have hU : Icc (0 : ℝ) 2 = Icc 0 1 ∪ Icc 1 2 :=
    (Icc_union_Icc_eq_Icc zero_le_one one_le_two).symm
  have hγ : ContinuousOn γ (Icc 0 2) := by
    rw [hU]; exact (hγ₁.congr eγ₁).union_of_isClosed (hγ₂.congr eγ₂) isClosed_Icc isClosed_Icc
  have hv : ContinuousOn v (Icc 0 2) := by
    rw [hU]; exact (hc₁.congr ev₁).union_of_isClosed (hc₂.congr ev₂) isClosed_Icc isClosed_Icc
  refine ⟨0, 2, γ, v, zero_le_two, (eγ₁ ⟨le_rfl, zero_le_one⟩).trans ha₁,
    (eγ₂ ⟨one_le_two, le_rfl⟩).trans hb₂, hγ, hv, ?_, ?_⟩
  · have h₁ : ∀ t, HasDerivWithinAt (e ∘ γ) (v t) (Icc 0 1) t := fun t => by
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · rw [ev₁ ht]
        exact (hd₁ t ht).congr (fun s hs => congrArg e (eγ₁ hs)) (congrArg e (eγ₁ ht))
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
    have h₂ : ∀ t, HasDerivWithinAt (e ∘ γ) (v t) (Icc 1 2) t := fun t => by
      by_cases ht : t ∈ Icc (1 : ℝ) 2
      · rw [ev₂ ht]
        exact (hd₂ t ht).congr (fun s hs => congrArg e (eγ₂ hs)) (congrArg e (eγ₂ ht))
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
    intro t _
    rw [hU]
    exact (h₁ t).union (h₂ t)
  · have hq := continuousOn_speed he hA hγ hv
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
      ((hq.mono (by rw [uIcc_of_le zero_le_one, hU]; exact subset_union_left)).intervalIntegrable)
      ((hq.mono (by rw [uIcc_of_le one_le_two, hU]; exact subset_union_right)).intervalIntegrable)]
    congr 1
    · apply intervalIntegral.integral_congr
      intro t ht; rw [uIcc_of_le zero_le_one] at ht
      simp only [eγ₁ ht, ev₁ ht]
    · apply intervalIntegral.integral_congr
      intro t ht; rw [uIcc_of_le one_le_two] at ht
      simp only [eγ₂ ht, ev₂ ht]

/-- If the derivative f' of f on the image of M is bounded by C times the speed of the form, then
the increment of f between two points is at most C times the length of every C¹ path that joins
them. -/
theorem norm_sub_le_of_mem_pathCosts (he : Continuous e) (hA : ContinuousOn A (range e))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {f' : E → E →L[ℝ] F} (hf : ∀ z ∈ range e, HasFDerivAt f (f' z) z)
    (hf' : ContinuousOn f' (range e)) {C : ℝ}
    (hC : ∀ z ∈ range e, ∀ v, ‖f' z v‖ ≤ C * Real.sqrt (2 * formValue (A z) v))
    {x y : M} {L : ℝ} (hL : L ∈ pathCosts e A x y) : ‖f (e y) - f (e x)‖ ≤ C * L := by
  obtain ⟨a, b, γ, v, hab, rfl, rfl, hγ, hv, hd, rfl⟩ := hL
  have hr : ∀ t, e (γ t) ∈ range e := fun t => mem_range_self (γ t)
  have hder : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun t => f (e (γ t))) (f' (e (γ t)) (v t)) (Icc a b) t :=
    fun t ht => (hf _ (hr t)).comp_hasDerivWithinAt t (hd t ht)
  have hi : IntervalIntegrable (fun t => f' (e (γ t)) (v t)) volume a b := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab]
    exact (hf'.comp (he.comp_continuousOn hγ) fun t _ => hr t).clm_apply hv
  have hq : IntervalIntegrable (fun t => Real.sqrt (2 * formValue (A (e (γ t))) (v t)))
      volume a b := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab]
    exact continuousOn_speed he hA hγ hv
  have h : ∫ t in a..b, f' (e (γ t)) (v t) = f (e (γ b)) - f (e (γ a)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
      (fun t ht => (hder t ht).continuousWithinAt) _ hi
    intro t ht
    exact ((hder t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
  rw [← h, ← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.norm_integral_le_integral_norm hab).trans
    (intervalIntegral.integral_mono_on hab hi.norm (hq.const_mul C) fun t _ => hC _ (hr t) _)

/-- If the speed of the form is at least the norm, then the length of every C¹ path is at least the
norm distance of its endpoints. -/
theorem dist_le_of_mem_pathCosts [CompleteSpace E] (he : Continuous e)
    (hA : ContinuousOn A (range e))
    (hlow : ∀ z ∈ range e, ∀ v, ‖v‖ ≤ Real.sqrt (2 * formValue (A z) v))
    {x y : M} {L : ℝ} (hL : L ∈ pathCosts e A x y) : dist (e x) (e y) ≤ L := by
  have h := norm_sub_le_of_mem_pathCosts he hA (f := id)
    (f' := fun _ => ContinuousLinearMap.id ℝ E) (fun z _ => hasFDerivAt_id z) continuousOn_const
    (C := 1) (fun z hz v => by simpa using hlow z hz v) hL
  rwa [one_mul, id, id, ← dist_eq_norm, dist_comm] at h

/-- The path distance of a form is complete if the speed is at least the norm and there is a C¹
function ρ on the image of M that has compact sublevel sets and whose derivative is at most C
times the speed. The function ρ is then bounded on bounded sets of the path distance. -/
theorem IsFormDistance.completeSpace_of_exhaustion [CompleteSpace E] (hd : IsFormDistance e A)
    (he : IsOpenEmbedding e) (hA : ContinuousOn A (range e))
    (hlow : ∀ z ∈ range e, ∀ v, ‖v‖ ≤ Real.sqrt (2 * formValue (A z) v))
    {ρ : E → ℝ} (hρ : ContDiffOn ℝ 1 ρ (range e)) {C : ℝ}
    (hC : ∀ z ∈ range e, ∀ v, |fderiv ℝ ρ z v| ≤ C * Real.sqrt (2 * formValue (A z) v))
    (hK : ∀ B : ℝ, IsCompact {z ∈ range e | ρ z ≤ B}) : CompleteSpace M := by
  have hle : ∀ x y : M, dist (e x) (e y) ≤ dist x y := fun x y =>
    (hd x y).2 fun _ h => dist_le_of_mem_pathCosts he.continuous hA hlow h
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  obtain ⟨R, -, hR⟩ := cauchySeq_bdd hf
  have hB : ∀ n, e (f n) ∈ {z ∈ range e | ρ z ≤ ρ (e (f 0)) + |C| * (R + 1)} := by
    intro n
    refine ⟨mem_range_self _, ?_⟩
    obtain ⟨L, hL, hLR⟩ := hd.exists_cost_lt (f 0) (f n) one_pos
    have h0 : 0 ≤ L := dist_nonneg.trans ((hd _ _).1 hL)
    have h1 := norm_sub_le_of_mem_pathCosts he.continuous hA
      (fun z hz => ((hρ.contDiffAt (he.isOpen_range.mem_nhds hz)).differentiableAt
        (by norm_num)).hasFDerivAt)
      (hρ.continuousOn_fderiv_of_isOpen he.isOpen_range le_rfl) hC hL
    have h2 : C * L ≤ |C| * (R + 1) := (mul_le_mul_of_nonneg_right (le_abs_self C) h0).trans
      (mul_le_mul_of_nonneg_left (by linarith [hR 0 n]) (abs_nonneg C))
    linarith [(le_abs_self _).trans h1]
  have hcs : CauchySeq fun n => e (f n) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa using hle x y).cauchySeq_comp hf
  obtain ⟨_, ⟨⟨x, rfl⟩, -⟩, hx⟩ := cauchySeq_tendsto_of_isComplete (hK _).isComplete hB hcs
  exact ⟨x, he.isInducing.tendsto_nhds_iff.mpr hx⟩

end Costs

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Set E} {A : E → E →L[ℂ] E}

/-- For a field that is continuous on the open set D, a point x of D is joined to all nearby
points y by paths in D of length at most K |y - x|. -/
private theorem exists_mem_pathCosts_segment (hD : IsOpen D) (hA : ContinuousOn A D) (x : D) :
    ∃ ε > 0, ∃ K > 0, ∀ y : D, dist y x < ε →
      ∃ L ∈ pathCosts (Subtype.val : D → E) A x y, L ≤ K * dist y x := by
  have hAx : ContinuousAt A x := hA.continuousAt (hD.mem_nhds x.2)
  have hev : ∀ᶠ z in 𝓝 (x : E), ‖A z‖ < ‖A x‖ + 1 :=
    hAx.norm.eventually_lt_const (by linarith)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hev.and (hD.mem_nhds x.2))
  set K := ‖A x‖ + 1
  have hK : 0 < K := by positivity
  refine ⟨ε, hε, 2 * K + 1, by positivity, fun y hy => ?_⟩
  set w : E := y - x with hw
  have hdist : dist y x = ‖w‖ := by rw [Subtype.dist_eq, dist_eq_norm]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (x : E) + t • w ∈ ball (x : E) ε := fun t ht =>
    (convex_ball (x : E) ε).add_smul_sub_mem (mem_ball_self hε) hy ht
  classical
  let γ : ℝ → D := fun t => if h : (x : E) + t • w ∈ D then ⟨_, h⟩ else x
  have eγ : EqOn (Subtype.val ∘ γ) (fun t => (x : E) + t • w) (Icc 0 1) := fun t ht => by
    have h : (x : E) + t • w ∈ D := (hball (hseg t ht)).2
    simp [γ, h]
  have hγ : ContinuousOn γ (Icc 0 1) :=
    IsInducing.subtypeVal.continuousOn_iff.mpr (ContinuousOn.congr (by fun_prop) eγ)
  have h0 : γ 0 = x := Subtype.ext (by simpa using eγ ⟨le_rfl, zero_le_one⟩)
  have h1 : γ 1 = y := Subtype.ext (by simpa [hw] using eγ ⟨zero_le_one, le_rfl⟩)
  refine ⟨_, ⟨0, 1, γ, fun _ => w, zero_le_one, h0, h1, hγ, continuousOn_const, fun t ht => ?_,
    rfl⟩, ?_⟩
  · refine HasDerivWithinAt.congr ?_ eγ (eγ ht)
    simpa using (((hasDerivAt_id t).smul_const w).const_add (x : E)).hasDerivWithinAt
  · have hq : IntervalIntegrable (fun t => Real.sqrt (2 * formValue (A (γ t)) w))
        volume (0 : ℝ) 1 := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le zero_le_one]
      exact continuousOn_speed continuous_subtypeVal (by rwa [Subtype.range_coe]) hγ
        continuousOn_const
    refine (intervalIntegral.integral_mono_on zero_le_one hq intervalIntegrable_const
      (fun t ht => ?_)).trans (by simp [hdist] : (∫ _ in (0 : ℝ)..1, (2 * K + 1) * ‖w‖) ≤ _)
    have hb : ‖A (γ t)‖ < K := by
      rw [show (γ t : E) = x + t • w from eγ ht]; exact (hball (hseg t ht)).1
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h2 : formValue (A (γ t)) w ≤ K * ‖w‖ ^ 2 := by
      calc formValue (A (γ t)) w ≤ ‖inner ℂ w (A (γ t) w)‖ := Complex.re_le_norm _
        _ ≤ ‖w‖ * ‖A (γ t) w‖ := norm_inner_le_norm _ _
        _ ≤ ‖w‖ * (‖A (γ t)‖ * ‖w‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖w‖ * (K * ‖w‖) := by gcongr
        _ = _ := by ring
    nlinarith [mul_nonneg hK.le (sq_nonneg ‖w‖), mul_nonneg (sq_nonneg K) (sq_nonneg ‖w‖)]

/-- Let `D` be a connected open set and `A` a field that is continuous on `D` and whose speed is at
least the norm. Then the infimum of the lengths of the C¹ paths in `D` is a metric on `D` that
induces the topology of `D`. Completeness is not asserted. -/
theorem exists_isFormDistance [CompleteSpace E] (hD : IsOpen D) (hc : IsPreconnected D)
    (hA : ContinuousOn A D) (hlow : ∀ z ∈ D, ∀ v, ‖v‖ ≤ Real.sqrt (2 * formValue (A z) v)) :
    ∃ (M : Type u) (_ : MetricSpace M) (e : M → E),
      IsOpenEmbedding e ∧ range e = D ∧ IsFormDistance e A := by
  have hr : range (Subtype.val : D → E) = D := Subtype.range_coe
  have hA' : ContinuousOn A (range (Subtype.val : D → E)) := by rwa [hr]
  have hadd : ∀ {x y z : D} {L K : ℝ}, L ∈ pathCosts Subtype.val A x y →
      K ∈ pathCosts Subtype.val A y z → L + K ∈ pathCosts Subtype.val A x z :=
    fun hL hK => add_mem_pathCosts continuous_subtypeVal hA' hL hK
  have hle : ∀ {x y : D} {L : ℝ}, L ∈ pathCosts Subtype.val A x y → dist x y ≤ L :=
    fun hL => dist_le_of_mem_pathCosts continuous_subtypeVal hA' (by rwa [hr]) hL
  have hne : ∀ x y : D, (pathCosts Subtype.val A x y).Nonempty := by
    have : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hc
    refine PreconnectedSpace.induction₂' (fun x y : D => (pathCosts Subtype.val A x y).Nonempty)
      (fun x => ?_) ⟨fun x y z ⟨_, hL⟩ ⟨_, hK⟩ => ⟨_, hadd hL hK⟩⟩
    obtain ⟨ε, hε, K, -, h⟩ := exists_mem_pathCosts_segment hD hA x
    filter_upwards [ball_mem_nhds x hε] with y hy
    obtain ⟨L, hL, -⟩ := h y hy
    exact ⟨⟨L, hL⟩, by rw [pathCosts_comm]; exact ⟨L, hL⟩⟩
  let d : D → D → ℝ := fun x y => sInf (pathCosts Subtype.val A x y)
  have hglb : ∀ x y : D, IsGLB (pathCosts Subtype.val A x y) (d x y) := fun x y =>
    isGLB_csInf (hne x y) ⟨dist x y, fun _ h => hle h⟩
  have hdd : ∀ x y : D, dist x y ≤ d x y := fun x y => (hglb x y).2 fun _ h => hle h
  let m : MetricSpace D := MetricSpace.ofDistTopology d
    (fun x => by
      obtain ⟨ε, hε, K, -, h⟩ := exists_mem_pathCosts_segment hD hA x
      obtain ⟨L, hL, hLK⟩ := h x (by simpa using hε)
      exact le_antisymm (((hglb x x).1 hL).trans (by simpa using hLK))
        (dist_nonneg.trans (hdd x x)))
    (fun x y => by simp only [d]; rw [pathCosts_comm])
    (fun x y z => by
      have h1 : ∀ K ∈ pathCosts Subtype.val A y z, d x z - K ≤ d x y := fun K hK =>
        (hglb x y).2 fun L hL => by linarith [(hglb x z).1 (hadd hL hK)]
      have h2 : d x z - d x y ≤ d y z := (hglb y z).2 fun K hK => by linarith [h1 K hK]
      linarith)
    (fun s => by
      rw [Metric.isOpen_iff]
      refine forall₂_congr fun x _ => ⟨fun ⟨ε, hε, hs⟩ => ⟨ε, hε, fun y hy => hs ?_⟩,
        fun ⟨η, hη, hs⟩ => ?_⟩
      · rw [mem_ball, dist_comm]
        exact (hdd x y).trans_lt hy
      · obtain ⟨ε, hε, K, hK, h⟩ := exists_mem_pathCosts_segment hD hA x
        refine ⟨min ε (η / K), lt_min hε (by positivity), fun y hy => hs y ?_⟩
        obtain ⟨L, hL, hLK⟩ := h y (hy.trans_le (min_le_left _ _))
        have h2 := (lt_div_iff₀ hK).mp (hy.trans_le (min_le_right _ _))
        linarith [(hglb x y).1 hL])
    (fun x y h => dist_le_zero.mp ((hdd x y).trans_eq h))
  exact ⟨D, m, Subtype.val, hD.isOpenEmbedding_subtypeVal, hr, hglb⟩

/-- A criterion for the hypotheses of the main theorems. Let `D` be a bounded domain with a Kähler
form whose speed √(2 `formValue (A z) v`) is at least |v|. If there is a C¹ function ρ on `D`
with compact sublevel sets whose derivative is at most C times the speed, then the path distance
of the form is complete. -/
theorem IsBoundedCompleteKahlerDomain.of_exhaustion [CompleteSpace E] (hD : IsOpen D)
    (hc : IsConnected D) (hb : Bornology.IsBounded D) (hA : IsKahlerForm D A)
    (hlow : ∀ z ∈ D, ∀ v, ‖v‖ ≤ Real.sqrt (2 * formValue (A z) v))
    {ρ : E → ℝ} (hρ : ContDiffOn ℝ 1 ρ D) {C : ℝ}
    (hC : ∀ z ∈ D, ∀ v, |fderiv ℝ ρ z v| ≤ C * Real.sqrt (2 * formValue (A z) v))
    (hK : ∀ B : ℝ, IsCompact {z ∈ D | ρ z ≤ B}) : IsBoundedCompleteKahlerDomain D A := by
  obtain ⟨M, _, e, he, rfl, hd⟩ :=
    exists_isFormDistance hD hc.isPreconnected hA.contDiffOn.continuousOn hlow
  have : CompleteSpace M :=
    hd.completeSpace_of_exhaustion he hA.contDiffOn.continuousOn hlow hρ hC hK
  exact .of_isFormDistance hd he hA.contDiffOn hA.pos hA.isClassicallyClosed hc hb

end KahlerExtension
