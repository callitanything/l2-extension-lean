module

public import KahlerExtension.Cutoffs.Smooth.ComponentsMetric
public import KahlerExtension.Foundations.Current.ClassicalForm

/-!
# Kähler forms and bounded complete Kähler domains

The hypotheses of the main theorems, on a set `D` in a complex inner product space `E`.

* A real (1,1)-form ω on `D` is given by a field of operators `A : E → E →L[ℂ] E`. In
  terms of the inner product, which is conjugate linear in the first variable,
  ω(v, w) = Im ⟨v, A w⟩ - Im ⟨w, A v⟩ (`realTwoForm`), and ω(v, iv) = 2 Re ⟨v, A v⟩
  = 2 `formValue (A x) v` (`realTwoForm_j`). Only the Hermitian part of `A x` enters the form
  and the lengths. The identity operator gives dd^c|z|².
* `IsKahlerForm D A` says that ω is smooth, positive definite and closed on `D`. Smoothness
  is required of the operator field `A` itself, not only of its Hermitian part. Closedness
  is tested with the derivative of `A` in `E`. For an open set `D`, as in the main theorems,
  the values of `A` outside `D` play no role. For a set that is not open they can matter.
* The length of a C¹ curve is the integral of the square root of ω(γ', iγ')
  (`pathCosts`). `IsFormDistance e A` says that `e : M → E` identifies a metric space `M`
  with a subset of `E` such that the distance of `M` is the infimum of these lengths over
  the curves in `M`.
* `IsCompleteOnComponents D A` says that for each connected component of `D` there is such
  a model `M` that is a complete metric space, with `e` an open embedding onto the
  component. For a domain this is completeness of the Riemannian distance of ω.
* `IsBoundedCompleteKahlerDomain D A` collects the hypotheses of Theorems 1.1 and 1.2 and
  of Corollary 1.3.

`IsBoundedCompleteKahlerDomain.of_isFormDistance` constructs the bundle from a complete
metric space with the path distance of the form, and
`IsBoundedCompleteKahlerDomain.exists_model` recovers such a space.
-/

public section

noncomputable section

open Set Metric Topology
open scoped ContDiff

namespace KahlerExtension

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Set E} {A : E → E →L[ℂ] E}

/-- The operator field `A` represents a Kähler form on `D`. The set `D` need not be open or
connected here; completeness is a separate condition. If `D` is not open, the conditions
involve the values of `A` near `D` and not only on `D`. -/
structure IsKahlerForm (D : Set E) (A : E → E →L[ℂ] E) : Prop where
  /-- The coefficients are smooth on `D`. -/
  contDiffOn : ContDiffOn ℝ ∞ A D
  /-- The Hermitian form is positive definite at every point of `D`. -/
  pos : ∀ x ∈ D, ∀ v : E, v ≠ 0 → 0 < formValue (A x) v
  /-- The exterior derivative of the associated real two-form vanishes on `D`. -/
  isClassicallyClosed : IsClassicallyClosed D A

/-- `D` is a bounded domain in `E` and `A` represents a complete Kähler form on it. Openness
of `D` follows from completeness (`IsBoundedCompleteKahlerDomain.isOpen`). -/
structure IsBoundedCompleteKahlerDomain (D : Set E) (A : E → E →L[ℂ] E) : Prop
    extends IsKahlerForm D A where
  /-- `D` is connected, in particular nonempty. -/
  isConnected : IsConnected D
  /-- `D` is bounded for the norm of `E`. -/
  isBounded : Bornology.IsBounded D
  /-- The path distance of the form is complete. As `D` is connected, this refers to one
  metric space that models all of `D`. -/
  complete : IsCompleteOnComponents D A

/-- The quadratic form of a Kähler form is nonnegative at every point of D and every vector,
including zero. -/
theorem IsKahlerForm.formValue_nonneg (h : IsKahlerForm D A) :
    ∀ x ∈ D, ∀ v, 0 ≤ formValue (A x) v :=
  formValue_nonneg_of_pos h.pos

/-- The operator field of a Kähler form is of class C¹ on D. -/
theorem IsKahlerForm.contDiffOn_one (h : IsKahlerForm D A) : ContDiffOn ℝ 1 A D :=
  h.contDiffOn.of_le (by simp)

/-- A bounded complete Kähler domain is an open set. -/
theorem IsBoundedCompleteKahlerDomain.isOpen (h : IsBoundedCompleteKahlerDomain D A) :
    IsOpen D :=
  h.complete.isOpen

/-- The metric model of a bounded complete Kähler domain: a complete metric space whose
distance is the path distance of the form, with an open embedding onto `D`. -/
theorem IsBoundedCompleteKahlerDomain.exists_model (h : IsBoundedCompleteKahlerDomain D A) :
    ∃ (M : Type u) (_ : MetricSpace M) (_ : CompleteSpace M) (e : M → E),
      IsOpenEmbedding e ∧ range e = D ∧ IsFormDistance e A := by
  obtain ⟨x, hx⟩ := h.isConnected.nonempty
  obtain ⟨M, i, j, e, he, hr, hd⟩ := h.complete x hx
  exact ⟨M, i, j, e, he, hr.trans (h.isConnected.isPreconnected.connectedComponentIn hx), hd⟩

/-- Constructor from a metric model. `M` is a complete metric space in any universe, `e` is
an open embedding whose image is a bounded connected set, and the distance of `M` is the path
distance of a Kähler form on the image. -/
theorem IsBoundedCompleteKahlerDomain.of_isFormDistance {M : Type v} [MetricSpace M]
    [CompleteSpace M] {e : M → E} (hd : IsFormDistance e A) (he : IsOpenEmbedding e)
    (hA : ContDiffOn ℝ ∞ A (range e))
    (hp : ∀ x ∈ range e, ∀ v : E, v ≠ 0 → 0 < formValue (A x) v)
    (hclosed : IsClassicallyClosed (range e) A)
    (hc : IsConnected (range e)) (hb : Bornology.IsBounded (range e)) :
    IsBoundedCompleteKahlerDomain (range e) A where
  contDiffOn := hA
  pos := hp
  isClassicallyClosed := hclosed
  isConnected := hc
  isBounded := hb
  complete := by
    intro x hx
    -- `M` embeds in `E`, so it has a copy in the universe of `E`.
    have : Small.{u} M := small_of_injective he.injective
    let q : Shrink.{u} M ≃ M := (equivShrink M).symm
    let i : MetricSpace (Shrink.{u} M) := MetricSpace.induced q q.injective inferInstance
    let I : Shrink.{u} M ≃ᵢ M := ⟨q, fun _ _ => rfl⟩
    have hr : range (e ∘ I) = range e := I.surjective.range_comp e
    refine ⟨Shrink.{u} M, i, I.completeSpace, e ∘ I,
      he.comp I.toHomeomorph.isOpenEmbedding,
      by rw [hr, hc.isPreconnected.connectedComponentIn hx], fun a b => ?_⟩
    have hcosts : pathCosts (e ∘ I) A a b = pathCosts e A (I a) (I b) := by
      ext L; constructor
      · rintro ⟨s, t, γ, w, hst, rfl, rfl, hγ, hw, hder, rfl⟩
        exact ⟨s, t, I ∘ γ, w, hst, rfl, rfl, I.continuous.comp_continuousOn hγ, hw, hder, rfl⟩
      · rintro ⟨s, t, γ, w, hst, ha, hb, hγ, hw, hder, rfl⟩
        refine ⟨s, t, I.symm ∘ γ, w, hst, by simp [ha], by simp [hb],
          I.symm.continuous.comp_continuousOn hγ, hw, ?_, by simp⟩
        simpa [Function.comp_def] using hder
    rw [hcosts]
    exact hd (I a) (I b)

end KahlerExtension
