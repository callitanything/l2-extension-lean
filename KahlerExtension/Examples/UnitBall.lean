module

public import KahlerExtension.Cutoffs.KahlerDomain
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The unit ball as an instance of the hypotheses

In every finite dimension the unit ball carries the complete Kähler form with
Levi operator v / (1 - |z|²) + ⟨z, v⟩ z / (1 - |z|²)², which belongs to the
potential -log (1 - |z|²). The path infimum of this form is a complete metric
with the Euclidean topology. All hypotheses of Theorems 1.1 and 1.2 on the
domain and the form therefore hold together. The ball is pseudoconvex, so this
is a test of the hypotheses and not an instance of the new case.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ComplexConjugate

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The factor 1 / (1 - |z|²). -/
def unitBallScale (z : E) : ℝ := (1 - ‖z‖ ^ 2)⁻¹

/-- The Levi operator of -log (1 - |z|²), which sends v to
v / (1 - |z|²) + ⟨z, v⟩ z / (1 - |z|²)². -/
def unitBallForm (z : E) : E →L[ℂ] E :=
  (unitBallScale z) • ContinuousLinearMap.id ℂ E +
    (unitBallScale z ^ 2) • ((innerSL ℂ z).smulRight z)

/-- The value of the operator field at z on a vector v, written out. -/
theorem unitBallForm_apply (z v : E) :
    unitBallForm z v = (unitBallScale z : ℂ) • v +
      ((unitBallScale z ^ 2 : ℝ) : ℂ) • (inner ℂ z v • z) := by
  simp [unitBallForm, ← Complex.coe_smul]

omit [InnerProductSpace ℂ E] in
/-- On the open unit ball, 1 - |z|² is positive. -/
theorem unitBall_den_pos {z : E} (hz : z ∈ ball (0 : E) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  have : ‖z‖ < 1 := by simpa using hz
  nlinarith [norm_nonneg z]

omit [InnerProductSpace ℂ E] in
/-- On the open unit ball, 1 / (1 - |z|²) is at least 1. -/
theorem one_le_unitBallScale {z : E} (hz : z ∈ ball (0 : E) 1) : 1 ≤ unitBallScale z :=
  (one_le_inv₀ (unitBall_den_pos hz)).mpr (by nlinarith [norm_nonneg z])

/-- The quadratic form of the field is |v|² / (1 - |z|²) + |⟨z, v⟩|² / (1 - |z|²)². The factor
1 / (1 - |z|²) is written `unitBallScale z`, and the identity holds for all z. -/
theorem formValue_unitBallForm (z v : E) :
    formValue (unitBallForm z) v =
      unitBallScale z * ‖v‖ ^ 2 + unitBallScale z ^ 2 * ‖inner ℂ z v‖ ^ 2 := by
  have h : inner ℂ v (unitBallForm z v) =
      ((unitBallScale z * ‖v‖ ^ 2 + unitBallScale z ^ 2 * ‖inner ℂ z v‖ ^ 2 : ℝ) : ℂ) := by
    rw [unitBallForm_apply, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, ← inner_conj_symm v z, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  rw [formValue, h, Complex.ofReal_re]

/-- The operator field is smooth on the open unit ball. -/
theorem unitBallForm_contDiffOn : ContDiffOn ℝ ∞ (unitBallForm (E := E)) (ball 0 1) := by
  have hB : IsBoundedBilinearMap ℝ (fun p : E × E => (innerSL ℂ p.1).smulRight p.2) :=
    { add_left := by intro x y z; ext v; simp [add_smul]
      smul_left := by
        intro c x y; ext v
        simp [← Complex.coe_smul, mul_smul]
      add_right := by intro x y z; ext v; simp
      smul_right := by
        intro c x y; ext v
        simp [← Complex.coe_smul, smul_smul, mul_comm]
      bound := ⟨1, one_pos, fun x y => by simp [ContinuousLinearMap.norm_smulRight_apply]⟩ }
  have hs : ContDiffOn ℝ ∞ (unitBallScale (E := E)) (ball 0 1) :=
    ContDiffOn.inv (contDiff_const.sub (contDiff_norm_sq ℂ)).contDiffOn
      fun z hz => (unitBall_den_pos hz).ne'
  have h2 : ContDiff ℝ ∞ (fun z : E => (innerSL ℂ z).smulRight z) :=
    hB.contDiff.comp (contDiff_id.prodMk contDiff_id)
  exact (hs.smul contDiffOn_const).add ((hs.pow 2).smul h2.contDiffOn)

/-- The speed of a velocity v at z in the convention of `pathCosts`. -/
def unitBallSpeed (z v : E) : ℝ := Real.sqrt (2 * formValue (unitBallForm z) v)

/-- On the open unit ball the speed of a vector is at least its Euclidean norm. -/
theorem norm_le_unitBallSpeed {z : E} (hz : z ∈ ball (0 : E) 1) (v : E) :
    ‖v‖ ≤ unitBallSpeed z v := by
  apply Real.le_sqrt_of_sq_le
  rw [formValue_unitBallForm]
  have := one_le_unitBallScale hz
  nlinarith [sq_nonneg ‖v‖, sq_nonneg (unitBallScale z * ‖inner ℂ z v‖)]

/-- On the open unit ball the derivative of the potential -log (1 - |z|²) in the direction v,
which is 2 Re ⟨z, v⟩ / (1 - |z|²), has absolute value at most twice the speed of v. -/
theorem abs_deriv_potential_le_unitBallSpeed {z : E} (hz : z ∈ ball (0 : E) 1) (v : E) :
    |unitBallScale z * (2 * (inner ℂ z v).re)| ≤ 2 * unitBallSpeed z v := by
  have hs : 0 ≤ unitBallScale z := by linarith [one_le_unitBallScale hz]
  have h1 : unitBallScale z * ‖inner ℂ z v‖ ≤ unitBallSpeed z v := by
    apply Real.le_sqrt_of_sq_le
    rw [formValue_unitBallForm]
    nlinarith [sq_nonneg (unitBallScale z * ‖inner ℂ z v‖), mul_nonneg hs (sq_nonneg ‖v‖)]
  rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_two]
  have := Complex.abs_re_le_norm (inner ℂ z v)
  nlinarith [mul_le_mul_of_nonneg_left this hs]

/-- On the open unit ball the speed of v is at most 2 K |v| if 1 / (1 - |z|²) ≤ K. -/
theorem unitBallSpeed_le {z : E} {K : ℝ} (hz : z ∈ ball (0 : E) 1)
    (hK : unitBallScale z ≤ K) (v : E) :
    unitBallSpeed z v ≤ 2 * K * ‖v‖ := by
  have h1 := one_le_unitBallScale hz
  have hz1 : ‖z‖ ≤ 1 := by simpa using (ball_subset_closedBall hz)
  have hK0 : 0 ≤ K := by linarith
  apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [formValue_unitBallForm]
  have hi : ‖inner ℂ z v‖ ≤ ‖v‖ := (norm_inner_le_norm z v).trans (by nlinarith [norm_nonneg v])
  have hi2 : ‖inner ℂ z v‖ ^ 2 ≤ ‖v‖ ^ 2 := by gcongr
  have a1 : unitBallScale z * ‖v‖ ^ 2 ≤ K ^ 2 * ‖v‖ ^ 2 := by gcongr; nlinarith
  have a2 : unitBallScale z ^ 2 * ‖inner ℂ z v‖ ^ 2 ≤ K ^ 2 * ‖v‖ ^ 2 := by gcongr
  nlinarith

/-- The speed is homogeneous of degree one for nonnegative real factors. -/
theorem unitBallSpeed_smul (z v : E) {c : ℝ} (hc : 0 ≤ c) :
    unitBallSpeed z (c • v) = c * unitBallSpeed z v := by
  unfold unitBallSpeed
  rw [← Complex.coe_smul, formValue_smul, Complex.normSq_ofReal,
    show 2 * (c * c * formValue (unitBallForm z) v) =
      c ^ 2 * (2 * formValue (unitBallForm z) v) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- The speed is continuous along continuous families of points of the open unit ball and vectors.
-/
theorem unitBallSpeed_continuousOn {X : Type*} [TopologicalSpace X] {S : Set X} {g v : X → E}
    (hg : ContinuousOn g S) (hv : ContinuousOn v S) (hm : MapsTo g S (ball 0 1)) :
    ContinuousOn (fun t => unitBallSpeed (g t) (v t)) S := by
  have ha : ContinuousOn (fun t => unitBallForm (g t)) S :=
    unitBallForm_contDiffOn.continuousOn.comp hg hm
  have hi : ContinuousOn (fun t => inner ℂ (v t) (unitBallForm (g t) (v t))) S :=
    hv.inner (ha.clm_apply hv)
  exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hi)).sqrt

/-- A C¹ path on [a, b] in the ball from x to y with velocity v. -/
structure IsUnitBallPath (x y : E) (a b : ℝ) (g v : ℝ → E) : Prop where
  /-- The parameter interval is nonempty, possibly a point. -/
  hab : a ≤ b
  /-- The path starts at `x`. -/
  ha : g a = x
  /-- The path ends at `y`. -/
  hb : g b = y
  /-- The path is continuous on the closed interval. -/
  hg : ContinuousOn g (Icc a b)
  /-- The velocity is continuous on the closed interval. -/
  hv : ContinuousOn v (Icc a b)
  /-- `v` is the derivative of `g` within the closed interval, one-sided at its ends. -/
  hd : ∀ t ∈ Icc a b, HasDerivWithinAt g (v t) (Icc a b) t
  /-- The path stays in the open unit ball. -/
  hm : MapsTo g (Icc a b) (ball 0 1)

/-- The lengths of the C¹ paths in the ball from x to y. -/
def unitBallCosts (x y : E) : Set ℝ :=
  {L | ∃ a b g v, IsUnitBallPath x y a b g v ∧ L = ∫ t in a..b, unitBallSpeed (g t) (v t)}

/-- If the speed of f is at most C times the speed of the path, then the
increment of f is at most C times the length of the path. -/
theorem norm_sub_le_unitBallCost {x y : E} {a b : ℝ} {g v : ℝ → E} (h : IsUnitBallPath x y a b g v)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f f' : ℝ → F) (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf' : ContinuousOn f' (Icc a b)) {C : ℝ}
    (hC : ∀ t ∈ Icc a b, ‖f' t‖ ≤ C * unitBallSpeed (g t) (v t)) :
    ‖f b - f a‖ ≤ C * ∫ t in a..b, unitBallSpeed (g t) (v t) := by
  have hi : IntervalIntegrable f' volume a b := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le h.hab]
  have hq : IntervalIntegrable (fun t => unitBallSpeed (g t) (v t)) volume a b := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le h.hab]
    exact unitBallSpeed_continuousOn h.hg h.hv h.hm
  have e : ∫ t in a..b, f' t = f b - f a := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h.hab
      (fun t ht => (hf t ht).continuousWithinAt) _ hi
    intro t ht
    exact ((hf t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
  rw [← e, ← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.norm_integral_le_integral_norm h.hab).trans
    (intervalIntegral.integral_mono_on h.hab hi.norm (hq.const_mul C) hC)

variable [FiniteDimensional ℂ E]

/-- The length of every path in the ball is at least the Euclidean distance of its endpoints. -/
theorem dist_le_unitBallCost {x y : E} {L : ℝ} (hL : L ∈ unitBallCosts x y) : dist x y ≤ L := by
  obtain ⟨a, b, g, v, h, rfl⟩ := hL
  have := norm_sub_le_unitBallCost h g v h.hd h.hv (C := 1)
    (fun t ht => by simpa using norm_le_unitBallSpeed (h.hm ht) (v t))
  rw [h.ha, h.hb, one_mul] at this
  rwa [dist_comm, dist_eq_norm]

/-- The potential -log (1 - |z|²), which tends to infinity at the boundary. -/
def unitBallPotential (z : E) : ℝ := -Real.log (1 - ‖z‖ ^ 2)

omit [FiniteDimensional ℂ E] in
/-- The difference of the values of the potential at the endpoints of a path in the ball is at
most twice the length of the path. -/
theorem abs_potential_sub_le_unitBallCost {x y : E} {L : ℝ} (hL : L ∈ unitBallCosts x y) :
    |unitBallPotential y - unitBallPotential x| ≤ 2 * L := by
  obtain ⟨a, b, g, v, h, rfl⟩ := hL
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => unitBallPotential (g t))
      (unitBallScale (g t) * (2 * (inner ℂ (g t) (v t)).re)) (Icc a b) t := by
    intro t ht
    let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
    have h1 : HasDerivWithinAt (fun t => ‖g t‖ ^ 2) (2 * inner ℝ (g t) (v t)) (Icc a b) t :=
      (h.hd t ht).norm_sq
    have h2 := ((h1.const_sub 1).log (unitBall_den_pos (h.hm ht)).ne').neg
    have e : unitBallScale (g t) * (2 * (inner ℂ (g t) (v t)).re) =
        -(-(2 * inner ℝ (g t) (v t)) / (1 - ‖g t‖ ^ 2)) := by
      change unitBallScale (g t) * (2 * (inner ℂ (g t) (v t)).re) =
        -(-(2 * (inner ℂ (g t) (v t)).re) / (1 - ‖g t‖ ^ 2))
      simp only [unitBallScale]; ring
    rw [e]; exact h2
  have hc : ContinuousOn (fun t => unitBallScale (g t) * (2 * (inner ℂ (g t) (v t)).re))
      (Icc a b) := by
    apply ContinuousOn.mul
    · exact (continuousOn_const.sub (h.hg.norm.pow 2)).inv₀
        fun t ht => (unitBall_den_pos (h.hm ht)).ne'
    · exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (h.hg.inner h.hv))
  have := norm_sub_le_unitBallCost h _ _ hd hc (C := 2)
    (fun t ht => by simpa only [Real.norm_eq_abs] using
      abs_deriv_potential_le_unitBallSpeed (h.hm ht) (v t))
  simpa [h.ha, h.hb] using this

omit [FiniteDimensional ℂ E] in
/-- Two points of the closed ball of radius r < 1 are joined by a path of length at most 2 / (1 -
r²) times their Euclidean distance. -/
theorem exists_unitBallCost_segment {x y : E} {r : ℝ} (hr : r < 1) (hx : x ∈ closedBall (0 : E) r)
    (hy : y ∈ closedBall (0 : E) r) : ∃ L ∈ unitBallCosts x y, L ≤ 2 * (1 - r ^ 2)⁻¹ * ‖y - x‖ := by
  have hr0 : 0 ≤ r := (norm_nonneg x).trans (by simpa using hx)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ closedBall (0 : E) r := fun t ht =>
    (convex_closedBall (0 : E) r).add_smul_sub_mem hx hy ht
  have h : IsUnitBallPath x y 0 1 (fun t => x + t • (y - x)) (fun _ => y - x) := by
    refine ⟨zero_le_one, by simp, by simp, by fun_prop, continuousOn_const, fun t _ => ?_,
      fun t ht => closedBall_subset_ball hr (hseg t ht)⟩
    simpa using (((hasDerivAt_id t).smul_const (y - x)).const_add x).hasDerivWithinAt
  refine ⟨_, ⟨0, 1, _, _, h, rfl⟩, ?_⟩
  have hq : IntervalIntegrable (fun t => unitBallSpeed (x + t • (y - x)) (y - x))
      volume (0 : ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le h.hab]
    exact unitBallSpeed_continuousOn h.hg h.hv h.hm
  refine (intervalIntegral.integral_mono_on zero_le_one hq intervalIntegrable_const
    (fun t ht => unitBallSpeed_le (h.hm ht) (K := (1 - r ^ 2)⁻¹) ?_ (y - x))).trans (by simp)
  have : ‖x + t • (y - x)‖ ≤ r := by simpa using hseg t ht
  unfold unitBallScale
  gcongr
  nlinarith

omit [FiniteDimensional ℂ E] in
/-- Any two points of the open unit ball are joined by a C¹ path in the ball. -/
theorem unitBallCosts_nonempty {x y : E} (hx : x ∈ ball (0 : E) 1) (hy : y ∈ ball (0 : E) 1) :
    (unitBallCosts x y).Nonempty := by
  have hr : max ‖x‖ ‖y‖ < 1 := max_lt (by simpa using hx) (by simpa using hy)
  obtain ⟨L, hL, _⟩ := exists_unitBallCost_segment hr (x := x) (y := y) (by simp) (by simp)
  exact ⟨L, hL⟩

omit [FiniteDimensional ℂ E] in
/-- A monotone C¹ change of parameter preserves the length. -/
theorem unitBallPath_reparam {x y : E} {a b c d : ℝ} {g v : ℝ → E}
    (h : IsUnitBallPath x y a b g v) (hcd : c ≤ d)
    (f f' : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') (hfc : f c = a)
    (hfd : f d = b) (hm : MapsTo f (Icc c d) (Icc a b)) (hp : ∀ t ∈ Icc c d, 0 ≤ f' t) :
    IsUnitBallPath x y c d (g ∘ f) (fun t => f' t • v (f t)) ∧
      ∫ t in c..d, unitBallSpeed (g (f t)) (f' t • v (f t)) =
        ∫ t in a..b, unitBallSpeed (g t) (v t) := by
  have hfcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  refine ⟨⟨hcd, by simp [hfc, h.ha], by simp [hfd, h.hb], h.hg.comp hfcont.continuousOn hm,
    hf'.continuousOn.smul (h.hv.comp hfcont.continuousOn hm),
    fun t ht => (h.hd (f t) (hm ht)).scomp t (hf t).hasDerivWithinAt hm, h.hm.comp hm⟩, ?_⟩
  have hq := unitBallSpeed_continuousOn h.hg h.hv h.hm
  have key := intervalIntegral.integral_comp_mul_deriv'' (a := c) (b := d) (f := f) (f' := f')
    (g := fun t => unitBallSpeed (g t) (v t)) hfcont.continuousOn
    (fun t _ => (hf t).hasDerivWithinAt)
    hf'.continuousOn (by rw [uIcc_of_le hcd]; exact hq.mono hm.image_subset)
  rw [hfc, hfd] at key
  rw [← key]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hcd] at ht
  simp only [Function.comp]
  rw [unitBallSpeed_smul _ _ (hp t ht), mul_comm]

omit [FiniteDimensional ℂ E] in
/-- The lengths of the paths from x to y are also lengths of paths from y to x. -/
theorem unitBallCosts_symm {x y : E} {L : ℝ} (hL : L ∈ unitBallCosts x y) :
    L ∈ unitBallCosts y x := by
  obtain ⟨a, b, g, v, h, rfl⟩ := hL
  have hm : MapsTo (fun t : ℝ => -t) (Icc (-b) (-a)) (Icc a b) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨-b, -a, fun t => g (-t), fun t => -v (-t), ⟨by linarith [h.hab], by simp [h.hb],
    by simp [h.ha], h.hg.comp continuous_neg.continuousOn hm,
    (h.hv.comp continuous_neg.continuousOn hm).neg, fun t ht => ?_, h.hm.comp hm⟩, ?_⟩
  · simpa [Function.comp_def] using
      (h.hd (-t) (hm ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hm
  · have e : ∀ z w : E, unitBallSpeed z (-w) = unitBallSpeed z w := fun z w => by
      simp [unitBallSpeed, formValue]
    simp_rw [e]
    rw [intervalIntegral.integral_comp_neg (fun t => unitBallSpeed (g t) (v t))]
    simp

omit [FiniteDimensional ℂ E] in
/-- The sum of a length of a path from x to y and a length of a path from y to z is the length of
a C¹ path from x to z. -/
theorem unitBallCosts_add {x y z : E} {L K : ℝ} (hL : L ∈ unitBallCosts x y)
    (hK : K ∈ unitBallCosts y z) :
    L + K ∈ unitBallCosts x z := by
  obtain ⟨a, b, g, v, h, rfl⟩ := hL
  obtain ⟨a', b', g', v', h', rfl⟩ := hK
  -- Both paths are reparametrized with zero speed at the ends, so the join is C¹.
  let σ : ℝ → ℝ := fun t => 3 * t ^ 2 - 2 * t ^ 3
  have hσ : ∀ t, HasDerivAt σ (6 * t - 6 * t ^ 2) t := fun t => by
    convert ((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2) using 1
    push_cast; ring
  have hσm : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ σ t ∧ σ t ≤ 1 := fun t ht => by
    simp only [σ]
    constructor
    · nlinarith [mul_nonneg (sq_nonneg t) (by linarith [ht.2] : (0 : ℝ) ≤ 3 - 2 * t)]
    · nlinarith [mul_nonneg (sq_nonneg (1 - t)) (by linarith [ht.1] : (0 : ℝ) ≤ 1 + 2 * t)]
  obtain ⟨p1, e1⟩ := unitBallPath_reparam h (c := 0) (d := 1) zero_le_one
    (fun t => a + (b - a) * σ t)
    (fun t => (b - a) * (6 * t - 6 * t ^ 2)) (fun t => ((hσ t).const_mul _).const_add a)
    (by fun_prop) (by simp [σ]) (by simp [σ]; ring)
    (fun t ht => by have := hσm t ht; constructor <;> nlinarith [h.hab])
    (fun t ht => mul_nonneg (by linarith [h.hab]) (by nlinarith [ht.1, ht.2]))
  obtain ⟨p2, e2⟩ := unitBallPath_reparam h' (c := 1) (d := 2) one_le_two
    (fun t => a' + (b' - a') * σ (t - 1))
    (fun t => (b' - a') * (6 * (t - 1) - 6 * (t - 1) ^ 2))
    (fun t => by
      have := ((hσ (t - 1)).comp t ((hasDerivAt_id t).sub_const 1))
      simpa using (this.const_mul (b' - a')).const_add a')
    (by fun_prop) (by simp [σ]) (by simp [σ]; ring)
    (fun t ht => by
      have := hσm (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      constructor <;> nlinarith [h'.hab])
    (fun t ht => mul_nonneg (by linarith [h'.hab]) (by nlinarith [ht.1, ht.2]))
  rw [← e1, ← e2]
  set g1 := g ∘ fun t => a + (b - a) * σ t
  set g2 := g' ∘ fun t => a' + (b' - a') * σ (t - 1)
  set v1 : ℝ → E := fun t => ((b - a) * (6 * t - 6 * t ^ 2)) • v (a + (b - a) * σ t) with hv1
  set v2 : ℝ → E := fun t => ((b' - a') * (6 * (t - 1) - 6 * (t - 1) ^ 2)) •
    v' (a' + (b' - a') * σ (t - 1)) with hv2
  let G : ℝ → E := fun t => if t ≤ 1 then g1 t else g2 t
  let V : ℝ → E := fun t => if t ≤ 1 then v1 t else v2 t
  have hG1 : EqOn G g1 (Icc 0 1) := fun t ht => by simp [G, ht.2]
  have hV1 : EqOn V v1 (Icc 0 1) := fun t ht => by simp [V, ht.2]
  have hG2 : EqOn G g2 (Icc 1 2) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h1
    · simp only [G, le_refl, ite_true]; exact p1.hb.trans p2.ha.symm
    · simp [G, not_le.mpr h1]
  have hV2 : EqOn V v2 (Icc 1 2) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h1
    · simp [V, hv1, hv2]
    · simp [V, not_le.mpr h1]
  have hU : Icc (0 : ℝ) 2 = Icc 0 1 ∪ Icc 1 2 := (Icc_union_Icc_eq_Icc zero_le_one one_le_two).symm
  have hcG : ContinuousOn G (Icc 0 2) := by
    rw [hU]; exact (p1.hg.congr hG1).union_of_isClosed (p2.hg.congr hG2) isClosed_Icc isClosed_Icc
  have hcV : ContinuousOn V (Icc 0 2) := by
    rw [hU]; exact (p1.hv.congr hV1).union_of_isClosed (p2.hv.congr hV2) isClosed_Icc isClosed_Icc
  have hmG : MapsTo G (Icc 0 2) (ball 0 1) := by
    rw [hU]; rintro t (ht | ht)
    · rw [hG1 ht]; exact p1.hm ht
    · rw [hG2 ht]; exact p2.hm ht
  refine ⟨0, 2, G, V, ⟨zero_le_two, (hG1 ⟨le_rfl, zero_le_one⟩).trans p1.ha,
    (hG2 ⟨one_le_two, le_rfl⟩).trans p2.hb, hcG, hcV, ?_, hmG⟩, ?_⟩
  · have d1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G (V t) (Icc 0 1) t := fun t ht => by
      rw [hV1 ht]; exact (p1.hd t ht).congr hG1 (hG1 ht)
    have d2 : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivWithinAt G (V t) (Icc 1 2) t := fun t ht => by
      rw [hV2 ht]; exact (p2.hd t ht).congr hG2 (hG2 ht)
    have n1 : ∀ t : ℝ, t ∉ Icc (0 : ℝ) 1 → HasDerivWithinAt G (V t) (Icc 0 1) t := fun t ht =>
      HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
    have n2 : ∀ t : ℝ, t ∉ Icc (1 : ℝ) 2 → HasDerivWithinAt G (V t) (Icc 1 2) t := fun t ht =>
      HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
    intro t _
    rw [hU]
    exact (by by_cases ht : t ∈ Icc (0 : ℝ) 1; exacts [d1 t ht, n1 t ht] :
      HasDerivWithinAt G (V t) (Icc 0 1) t).union
      (by by_cases ht : t ∈ Icc (1 : ℝ) 2; exacts [d2 t ht, n2 t ht])
  · have hQ := unitBallSpeed_continuousOn hcG hcV hmG
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
      ((hQ.mono (by rw [uIcc_of_le zero_le_one, hU]; exact subset_union_left)).intervalIntegrable)
      ((hQ.mono (by rw [uIcc_of_le one_le_two, hU]; exact subset_union_right)).intervalIntegrable)]
    congr 1
    · apply intervalIntegral.integral_congr
      intro t ht; rw [uIcc_of_le zero_le_one] at ht
      simp only [hG1 ht, hV1 ht]; rfl
    · apply intervalIntegral.integral_congr
      intro t ht; rw [uIcc_of_le one_le_two] at ht
      simp only [hG2 ht, hV2 ht]; rfl

/-- The points of the unit ball. This type carries the path metric of `unitBallForm`. -/
structure UnitBall (E : Type*) [NormedAddCommGroup E] where
  /-- The underlying vector. -/
  pt : E
  /-- The vector lies in the open unit ball. -/
  mem : pt ∈ ball (0 : E) 1

/-- The infimum of the lengths of the paths in the ball. -/
def unitBallDist (x y : UnitBall E) : ℝ := sInf (unitBallCosts x.pt y.pt)

/-- The set of the lengths of the paths from x to y is bounded below. -/
theorem unitBallCosts_bddBelow (x y : E) : BddBelow (unitBallCosts x y) :=
  ⟨dist x y, fun _ h => dist_le_unitBallCost h⟩

/-- The distance `unitBallDist x y` is the greatest lower bound of the lengths of the paths from x
to y in the ball. -/
theorem unitBallDist_isGLB (x y : UnitBall E) :
    IsGLB (unitBallCosts x.pt y.pt) (unitBallDist x y) :=
  isGLB_csInf (unitBallCosts_nonempty x.mem y.mem) (unitBallCosts_bddBelow _ _)

/-- The Euclidean distance is at most the path distance. -/
theorem dist_le_unitBallDist (x y : UnitBall E) : dist x.pt y.pt ≤ unitBallDist x y :=
  (unitBallDist_isGLB x y).2 fun _ h => dist_le_unitBallCost h

/-- The difference of the values of the potential at two points of the ball is at most twice their
path distance. -/
theorem abs_potential_sub_le_unitBallDist (x y : UnitBall E) :
    |unitBallPotential y.pt - unitBallPotential x.pt| ≤ 2 * unitBallDist x y := by
  have : |unitBallPotential y.pt - unitBallPotential x.pt| / 2 ≤ unitBallDist x y :=
    (unitBallDist_isGLB x y).2 fun _ h => by linarith [abs_potential_sub_le_unitBallCost h]
  linarith

/-- For two points of norm at most r < 1 the path distance is at most 2 / (1 - r²) times the
Euclidean distance. -/
theorem unitBallDist_le {x y : UnitBall E} {r : ℝ} (hr : r < 1)
    (hx : ‖x.pt‖ ≤ r) (hy : ‖y.pt‖ ≤ r) :
    unitBallDist x y ≤ 2 * (1 - r ^ 2)⁻¹ * dist x.pt y.pt := by
  obtain ⟨L, hL, h⟩ := exists_unitBallCost_segment hr (x := x.pt) (y := y.pt)
    (by simpa using hx) (by simpa using hy)
  rw [dist_comm, dist_eq_norm]
  exact ((unitBallDist_isGLB x y).1 hL).trans h

/-- The path distance `unitBallDist` is a metric on the unit ball. The topology of `UnitBall E` is
that of this metric. -/
instance UnitBall.instMetricSpace : MetricSpace (UnitBall E) where
  dist := unitBallDist
  dist_self x := le_antisymm
    ((unitBallDist_le (r := ‖x.pt‖) (by simpa using x.mem) le_rfl le_rfl).trans (by simp))
    (dist_nonneg.trans (dist_le_unitBallDist x x))
  dist_comm x y := by
    have : unitBallCosts x.pt y.pt = unitBallCosts y.pt x.pt := by
      ext L; exact ⟨unitBallCosts_symm, unitBallCosts_symm⟩
    change sInf _ = sInf _; rw [this]
  dist_triangle x y z := by
    have h1 : ∀ K ∈ unitBallCosts y.pt z.pt, unitBallDist x z - K ≤ unitBallDist x y := fun K hK =>
      (unitBallDist_isGLB x y).2 fun L hL => by
        linarith [(unitBallDist_isGLB x z).1 (unitBallCosts_add hL hK)]
    have h2 : unitBallDist x z - unitBallDist x y ≤ unitBallDist y z :=
      (unitBallDist_isGLB y z).2 fun K hK => by linarith [h1 K hK]
    linarith
  eq_of_dist_eq_zero {x y} h := by
    have : dist x.pt y.pt ≤ 0 := (dist_le_unitBallDist x y).trans_eq h
    have := dist_le_zero.mp this
    cases x; cases y; simpa using this

/-- The distance of `UnitBall E` is the path distance `unitBallDist`. -/
theorem UnitBall.dist_def (x y : UnitBall E) : dist x y = unitBallDist x y := rfl

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
/-- A point of `UnitBall E` is determined by its underlying vector. -/
theorem UnitBall.pt_injective : Function.Injective (UnitBall.pt : UnitBall E → E) := by
  rintro ⟨x, _⟩ ⟨y, _⟩ h; simpa using h

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
/-- The image of the inclusion of `UnitBall E` is the open unit ball of `E`. -/
theorem UnitBall.range_pt : range (UnitBall.pt : UnitBall E → E) = ball 0 1 := by
  ext z; exact ⟨fun ⟨x, h⟩ => h ▸ x.mem, fun h => ⟨⟨z, h⟩, rfl⟩⟩

/-- Points of the ball that are close to x in the Euclidean distance are close to x in the path
distance. -/
theorem UnitBall.exists_dist_lt (x : UnitBall E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : UnitBall E, dist y.pt x.pt < δ → dist y x < ε := by
  have hx : ‖x.pt‖ < 1 := by simpa using x.mem
  set r := (1 + ‖x.pt‖) / 2 with hr
  have hr1 : r < 1 := by linarith
  have hr0 : 0 ≤ r := by positivity
  set K := 2 * (1 - r ^ 2)⁻¹ with hK
  have hK0 : 0 < K := by
    have : 0 < 1 - r ^ 2 := by nlinarith
    positivity
  refine ⟨min (r - ‖x.pt‖) (ε / K), lt_min (by linarith) (by positivity), fun y hy => ?_⟩
  have h1 : ‖y.pt‖ ≤ r := by
    have := hy.trans_le (min_le_left _ _)
    rw [dist_eq_norm] at this
    linarith [norm_sub_norm_le y.pt x.pt]
  have h2 := unitBallDist_le hr1 h1 (by linarith : ‖x.pt‖ ≤ r)
  have h3 := hy.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ hK0] at h3
  rw [UnitBall.dist_def]
  linarith

/-- The inclusion of `UnitBall E` with the path distance into `E` is continuous. -/
theorem UnitBall.continuous_pt : Continuous (UnitBall.pt : UnitBall E → E) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa [UnitBall.dist_def] using dist_le_unitBallDist x y).continuous

/-- The inclusion of `UnitBall E` into `E` is an open embedding. The path distance therefore
induces the Euclidean topology. -/
theorem UnitBall.isOpenEmbedding_pt : IsOpenEmbedding (UnitBall.pt : UnitBall E → E) := by
  refine ⟨⟨isInducing_iff_nhds.mpr fun x => le_antisymm
    (map_le_iff_le_comap.mp UnitBall.continuous_pt.continuousAt) ?_, UnitBall.pt_injective⟩,
    by rw [UnitBall.range_pt]; exact isOpen_ball⟩
  intro S hS
  obtain ⟨ε, hε, hS⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨δ, hδ, h⟩ := UnitBall.exists_dist_lt x hε
  exact ⟨ball x.pt δ, ball_mem_nhds _ hδ, fun y hy => hS (h y hy)⟩

/-- A Cauchy sequence is bounded, so its potentials are bounded and its limit is
in the ball. -/
instance UnitBall.instCompleteSpace : CompleteSpace (UnitBall E) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  obtain ⟨R, hR0, hR⟩ := cauchySeq_bdd hf
  set B := unitBallPotential (f 0).pt + 2 * R
  have hB : ∀ n, ‖(f n).pt‖ ^ 2 ≤ 1 - Real.exp (-B) := by
    intro n
    have h1 := abs_potential_sub_le_unitBallDist (f 0) (f n)
    have h2 := hR 0 n
    rw [UnitBall.dist_def] at h2
    have h3 : -Real.log (1 - ‖(f n).pt‖ ^ 2) ≤ B := by
      change unitBallPotential (f n).pt ≤ unitBallPotential (f 0).pt + 2 * R
      linarith [(abs_le.mp h1).2]
    have h4 : Real.exp (-B) ≤ 1 - ‖(f n).pt‖ ^ 2 :=
      (Real.le_log_iff_exp_le (unitBall_den_pos (f n).mem)).mp (by linarith)
    linarith
  have hc : CauchySeq fun n => (f n).pt := by
    rw [Metric.cauchySeq_iff'] at hf ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf ε hε
    exact ⟨N, fun n hn => (dist_le_unitBallDist _ _).trans_lt (hN n hn)⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  have hx2 : ‖x‖ ^ 2 ≤ 1 - Real.exp (-B) := le_of_tendsto' (hx.norm.pow 2) hB
  have hxm : x ∈ ball (0 : E) 1 := by
    have : ‖x‖ < 1 := by nlinarith [Real.exp_pos (-B), norm_nonneg x]
    simpa using this
  exact ⟨⟨x, hxm⟩, (UnitBall.isOpenEmbedding_pt.isInducing.tendsto_nhds_iff).mpr hx⟩

/-- The metric on `UnitBall E` is the path metric of `unitBallForm`. -/
theorem isFormDistance_unitBall : IsFormDistance (UnitBall.pt : UnitBall E → E) unitBallForm := by
  intro x y
  have : pathCosts UnitBall.pt unitBallForm x y = unitBallCosts x.pt y.pt := by
    ext L; constructor
    · rintro ⟨a, b, γ, v, hab, rfl, rfl, hγ, hv, hd, rfl⟩
      exact ⟨a, b, UnitBall.pt ∘ γ, v, ⟨hab, rfl, rfl,
        UnitBall.continuous_pt.comp_continuousOn hγ, hv, hd,
        fun t _ => (γ t).mem⟩, rfl⟩
    · rintro ⟨a, b, g, v, h, rfl⟩
      classical
      let γ : ℝ → UnitBall E := fun t => if h : g t ∈ ball (0 : E) 1 then ⟨g t, h⟩ else x
      have e : EqOn (UnitBall.pt ∘ γ) g (Icc a b) := fun t ht => by
        change (γ t).pt = g t
        simp only [γ]; rw [dite_eq_left (h.hm ht)]
      refine ⟨a, b, γ, v, h.hab, UnitBall.pt_injective ?_, UnitBall.pt_injective ?_, ?_, h.hv,
        fun t ht => (h.hd t ht).congr e (e ht), ?_⟩
      · exact (e ⟨le_rfl, h.hab⟩).trans h.ha
      · exact (e ⟨h.hab, le_rfl⟩).trans h.hb
      · exact UnitBall.isOpenEmbedding_pt.isInducing.continuousOn_iff.mpr (h.hg.congr e)
      · apply intervalIntegral.integral_congr
        intro t ht; rw [uIcc_of_le h.hab] at ht
        have := e ht
        simp only [Function.comp] at this
        simp only [this, unitBallSpeed]
  rw [this]
  exact unitBallDist_isGLB x y

omit [FiniteDimensional ℂ E] in
/-- The derivative at t = 0 of the coefficient `realTwoForm` of the field at x + t a on the
constant vectors v and w, for x in the open unit ball. -/
theorem unitBallForm_hasDerivAt_line {x : E} (hx : x ∈ ball (0 : E) 1) (a v w : E) :
    HasDerivAt (fun t : ℝ => realTwoForm (unitBallForm (x + t • a)) v w)
      (unitBallScale x ^ 2 * (2 * (inner ℂ x a).re) * ((inner ℂ v w).im - (inner ℂ w v).im) +
        2 * unitBallScale x ^ 3 * (2 * (inner ℂ x a).re) *
          ((inner ℂ x w * inner ℂ v x).im - (inner ℂ x v * inner ℂ w x).im) +
        unitBallScale x ^ 2 * ((inner ℂ a w * inner ℂ v x + inner ℂ x w * inner ℂ v a).im -
          (inner ℂ a v * inner ℂ w x + inner ℂ x v * inner ℂ w a).im)) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
  have hs : HasDerivAt (fun t : ℝ => unitBallScale (x + t • a))
      (unitBallScale x ^ 2 * (2 * (inner ℂ x a).re)) 0 := by
    let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
    have h1 : HasDerivAt (fun t : ℝ => ‖x + t • a‖ ^ 2) (2 * inner ℝ (x + (0 : ℝ) • a) a) 0 :=
      hl.norm_sq
    have hne : 1 - ‖x + (0 : ℝ) • a‖ ^ 2 ≠ 0 := by simpa using (unitBall_den_pos hx).ne'
    have h2 := (h1.const_sub 1).inv hne
    have e : unitBallScale x ^ 2 * (2 * (inner ℂ x a).re) =
        -(-(2 * inner ℝ (x + (0 : ℝ) • a) a)) / (1 - ‖x + (0 : ℝ) • a‖ ^ 2) ^ 2 := by
      rw [zero_smul, add_zero]
      change unitBallScale x ^ 2 * (2 * (inner ℂ x a).re) =
        -(-(2 * (inner ℂ x a).re)) / (1 - ‖x‖ ^ 2) ^ 2
      simp only [unitBallScale]; rw [neg_neg, div_eq_mul_inv, ← inv_pow]; ring
    rw [e]; exact h2
  have hL (p : E) : HasDerivAt (fun t : ℝ => inner ℂ (x + t • a) p) (inner ℂ a p) 0 := by
    simpa using hl.inner ℂ (hasDerivAt_const (0 : ℝ) p)
  have hR (p : E) : HasDerivAt (fun t : ℝ => inner ℂ p (x + t • a)) (inner ℂ p a) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) p).inner ℂ hl
  have him {f : ℝ → ℂ} {f' : ℂ} (h : HasDerivAt f f' 0) : HasDerivAt (fun t => (f t).im) f'.im 0 :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h)
  have e : (fun t : ℝ => realTwoForm (unitBallForm (x + t • a)) v w) = fun t =>
      unitBallScale (x + t • a) * ((inner ℂ v w).im - (inner ℂ w v).im) +
        unitBallScale (x + t • a) ^ 2 *
        ((inner ℂ (x + t • a) w * inner ℂ v (x + t • a)).im -
          (inner ℂ (x + t • a) v * inner ℂ w (x + t • a)).im) := by
    funext t
    simp only [realTwoForm, unitBallForm_apply, inner_add_right, inner_smul_right,
      Complex.add_im, Complex.im_ofReal_mul]
    ring
  rw [e]
  have h := (hs.mul_const ((inner ℂ v w).im - (inner ℂ w v).im)).add ((hs.pow 2).mul
    ((him ((hL w).mul (hR v))).sub (him ((hL v).mul (hR w)))))
  convert h using 1
  simp
  ring

omit [FiniteDimensional ℂ E] in
/-- The form is closed. -/
theorem isClassicallyClosed_unitBallForm : IsClassicallyClosed (ball (0 : E) 1) unitBallForm := by
  have key : ∀ x ∈ ball (0 : E) 1, ∀ a v w : E,
      fderiv ℝ (fun z => realTwoForm (unitBallForm z) v w) x a =
      deriv (fun t : ℝ => realTwoForm (unitBallForm (x + t • a)) v w) 0 := by
    intro x hx a v w
    have hd : DifferentiableAt ℝ (fun z => realTwoForm (unitBallForm z) v w) x :=
      ((realTwoForm_contDiffOn (unitBallForm_contDiffOn.of_le (by simp)) v w).contDiffAt
        (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
    have hl : HasDerivAt (fun t : ℝ => x + t • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
    have hd' : HasFDerivAt (fun z => realTwoForm (unitBallForm z) v w)
        (fderiv ℝ (fun z => realTwoForm (unitBallForm z) v w) x) (x + (0 : ℝ) • a) := by
      simpa using hd.hasFDerivAt
    exact (hd'.comp_hasDerivAt (0 : ℝ) hl).deriv.symm
  intro x hx v w t
  rw [key x hx, key x hx, key x hx, (unitBallForm_hasDerivAt_line hx v w t).deriv,
    (unitBallForm_hasDerivAt_line hx w t v).deriv,
    (unitBallForm_hasDerivAt_line hx t v w).deriv]
  rw [← inner_conj_symm v x, ← inner_conj_symm w x, ← inner_conj_symm t x, ← inner_conj_symm w v,
    ← inner_conj_symm t w, ← inner_conj_symm v t]
  simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

omit [FiniteDimensional ℂ E] in
/-- The form is positive definite at every point of the open unit ball. -/
theorem unitBallForm_pos :
    ∀ x ∈ ball (0 : E) 1, ∀ v : E, v ≠ 0 → 0 < formValue (unitBallForm x) v := by
  intro x hx v hv
  rw [formValue_unitBallForm]
  have := one_le_unitBallScale hx
  have : 0 < ‖v‖ := norm_pos_iff.mpr hv
  positivity

/-- The unit ball with `unitBallForm` satisfies all hypotheses of the main theorems together,
in every finite dimension. The metric model is `UnitBall E` with the inclusion `UnitBall.pt`:
it is a complete metric space (`UnitBall.instCompleteSpace`), its distance is the path infimum
of the form (`isFormDistance_unitBall`), and the inclusion is an open embedding
(`UnitBall.isOpenEmbedding_pt`) with image the unit ball (`UnitBall.range_pt`). The ball is
pseudoconvex, so this is not an instance of the new case. -/
theorem isBoundedCompleteKahlerDomain_unitBall (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :
    IsBoundedCompleteKahlerDomain (ball (0 : E) 1) unitBallForm := by
  rw [← UnitBall.range_pt]
  apply IsBoundedCompleteKahlerDomain.of_isFormDistance isFormDistance_unitBall
    UnitBall.isOpenEmbedding_pt <;> rw [UnitBall.range_pt]
  · exact unitBallForm_contDiffOn
  · exact unitBallForm_pos
  · exact isClassicallyClosed_unitBallForm
  · exact ⟨⟨0, by simp⟩, (convex_ball _ _).isPreconnected⟩
  · exact isBounded_ball

end KahlerExtension
