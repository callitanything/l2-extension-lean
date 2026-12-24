module

public import KahlerExtension.Foundations.Plurisubharmonic.AnnularGrowth
public import KahlerExtension.Foundations.Plurisubharmonic.GluedBump

/-!
# A uniform choice of the outer radius

For the capacity criterion of Lemma 2.2, first fix a compact
range and an additive error. The outer radius is independent
of the actual test, as required for the small-mass argument.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {d H : ℝ}

/-- Given `p`, `r`, `H ≥ 1` and `d > 0`, there is a radius `R` larger than `1` and `r`, chosen
before the test function, with the following property. For every smooth test `u` with values in
`[0, 1]` and nonnegative Levi form on `closedBall p R` that exceeds `1/8` somewhere on
`closedBall p 1`, there is a real-valued plurisubharmonic function `g` on the whole space with
`g ≤ 0` on `closedBall p H`, `g ≤ -1/8` at the points of that ball where `u = 0`, and `g ≥ -d` at
some point of `closedBall p 1`. -/
theorem exists_growth_scale (p : E) (r : ℝ) (hH : 1 ≤ H) (hd : 0 < d) :
    ∃ R : ℝ, 1 < R ∧ r < R ∧
      ∀ u : E → ℝ, IsUnitLeviTest (closedBall p R) u →
        (∃ x ∈ closedBall p 1, 1 / 8 < u x) →
        ∃ g : E → ℝ, IsPSHOn (fun z => (g z : EReal)) univ ∧
          (∀ z ∈ closedBall p H, g z ≤ 0 ∧ (u z = 0 → g z ≤ -(1 / 8))) ∧
          ∃ x ∈ closedBall p 1, -d ≤ g x := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let α : ℝ := d / (Real.log (2 * H) + 1)
  have hlog0 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hα : 0 < α := by dsimp [α]; positivity
  have hαbound : α * Real.log (2 * H) ≤ d := by
    dsimp [α]
    have hh : 0 < Real.log (2 * H) + 1 := by linarith
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hh).2
    nlinarith
  let R : ℝ := max (Real.exp (2 / α)) (max r (2 * H)) + 1
  have hRexp : Real.exp (2 / α) ≤ R := by dsimp [R]; linarith [le_max_left (Real.exp (2 / α)) (max r (2 * H))]
  have hRr : r < R := by dsimp [R]; linarith [le_max_right (Real.exp (2 / α)) (max r (2 * H)), le_max_left r (2 * H)]
  have hRH : 2 * H ≤ R := by dsimp [R]; linarith [le_max_right (Real.exp (2 / α)) (max r (2 * H)), le_max_right r (2 * H)]
  have hR : 1 < R := by linarith
  have hlarge : 2 ≤ α * Real.log R := by
    have hh := Real.log_le_log (Real.exp_pos (2 / α)) hRexp
    rw [Real.log_exp] at hh
    have hm := mul_le_mul_of_nonneg_left hh hα.le
    have he : α * (2 / α) = 2 := by field_simp
    linarith
  refine ⟨R, hR, hRr, ?_⟩
  intro u hu ⟨z, hz, hzval⟩
  have hne : (closedBall p (1 : ℝ)).Nonempty := ⟨p, mem_closedBall_self (by norm_num)⟩
  obtain ⟨y, hy, hymax⟩ := (isCompact_closedBall p (1 : ℝ)).exists_isMaxOn hne hu.1.continuous.continuousOn
  let M : ℝ := u y
  have hM : 1 / 8 < M := hzval.trans_le (hymax hz)
  have hb : ∀ z ∈ closedBall p (1 : ℝ), u z ≤ M := fun z hz => hymax hz
  have hgrowth := annular_growth hR hα hlarge hu (show 0 ≤ M by linarith) hb
    (H := 2 * H) (by linarith) hRH
  have hu2 : IsUnitLeviTest (closedBall p (2 * H)) u :=
    ⟨hu.1, fun z hz => hu.2 z ((closedBall_subset_closedBall hRH) hz)⟩
  obtain ⟨g, hg, hgb⟩ := global_dip (p := p) (R := H) (by linarith) hu2
    (M := M + d) (by linarith) (fun z hz => (hgrowth z hz).trans (by linarith))
  refine ⟨g, hg, ?_, y, hy, ?_⟩
  · intro z hz
    exact ⟨(hgb z hz).2.1, (hgb z hz).2.2⟩
  · have hyH : y ∈ closedBall p H := (closedBall_subset_closedBall hH) hy
    have hh := (hgb y hyH).1
    dsimp [M] at hh
    linarith

end KahlerExtension
