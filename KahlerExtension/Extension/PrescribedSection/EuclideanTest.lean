module

public import KahlerExtension.Extension.PrescribedSection.LocalEnergyMA
public import KahlerExtension.Foundations.Levi.LeviNorm

/-!
# The Euclidean quadratic test

The first application of the product estimate in the planar
case of Lemma 3.3 uses a fixed quadratic on a ball of radius at most one.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {a b : E}

omit [FiniteDimensional ℂ E] in
/-- On a closed ball about p of radius at most 1 the function |z - p|² has values in [0, 1] and
nonnegative Levi form, so it is a unit Levi test. -/
theorem euclidean_levi_test (p : E) {s : ℝ} (hs : s ≤ 1) :
    IsUnitLeviTest (closedBall p s) (fun z : E => ‖z - p‖ ^ 2) := by
  refine ⟨(contDiff_id.sub contDiff_const).norm_sq ℂ, ?_⟩
  intro z hz
  have hh : ‖z - p‖ ≤ 1 := by simpa only [dist_eq_norm] using (mem_closedBall.mp hz).trans hs
  refine ⟨⟨sq_nonneg _, by nlinarith [norm_nonneg (z - p)]⟩, ?_⟩
  intro v
  rw [leviValue_norm_sub_sq]
  exact sq_nonneg _

omit [FiniteDimensional ℂ E] in
/-- For an orthonormal pair (a, b), the Euclidean mixed density `planeLevi` of |z - p|² is the
constant 16. -/
theorem euclidean_quadratic_density (p z : E)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) :
    planeLevi (ContinuousLinearMap.id ℂ E) a b (fun z : E => ‖z - p‖ ^ 2) z = 16 := by
  let I := ContinuousLinearMap.id ℂ E
  have he (v : E) : formValue I v = ‖v‖ ^ 2 := by
    simp [formValue, I, inner_self_eq_norm_sq_to_K, pow_two]
  have hp (v : E) : 0 ≤ formValue I v := by rw [he]; exact sq_nonneg _
  have hh (v : E) : leviValue (fun z : E => ‖z - p‖ ^ 2) z v = 1 * ‖v‖ ^ 2 :=
    (leviValue_norm_sub_sq p z v).trans (one_mul _).symm
  apply le_antisymm
  · refine (planeLevi_upper I a b hp ha hb hab (fun v => (hh v).le)).trans ?_
    norm_num [he, ha, hb]
  · refine le_trans ?_ (planeLevi_lower I a b hp ha hb hab (fun v => (hh v).ge))
    norm_num [he, ha, hb]

/-- The energy density of a covector with itself is the same for the Levi operator of |z - p|² as
for the identity operator. -/
theorem euclidean_quadratic_energy (p z a b : E) (l : E →L[ℝ] ℝ) :
    planeEnergy (smoothLeviField (fun z : E => ‖z - p‖ ^ 2) z) a b l l =
      planeEnergy (ContinuousLinearMap.id ℂ E) a b l l := by
  have hg := (euclidean_levi_test p (s := 1) le_rfl).1
  rw [planeEnergy_self, planeEnergy_self, (smoothLeviField_spec hg).2.2.1,
    leviValue_norm_sub_sq]
  simp [formValue, inner_self_eq_norm_sq_to_K, pow_two]

end KahlerExtension
