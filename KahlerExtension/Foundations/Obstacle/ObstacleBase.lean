module

public import KahlerExtension.Foundations.Plurisubharmonic.PSH
public import KahlerExtension.Foundations.Levi.LeviNorm
public import KahlerExtension.Foundations.Plurisubharmonic.SeriesLimit

/-!
# A global family with quadratic upper bounds

For the smooth tests in Lemma 2.2 the constraints will have
height zero on a smaller compact set and height one on a ball.
Imposing the translated bounds on the entire space permits
symmetric differences at every point.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff InnerProductSpace ENNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f : E → ℝ} {K : ℝ} {x : E}
  {C : ℝ} {B : Set (E × ℝ)}

/-- Continuous plurisubharmonic minorants subject to quadratic constraints. -/
def IsMinorant (B : Set (E × ℝ)) (C : ℝ) (f : E → ℝ) : Prop :=
  Continuous f ∧ IsPSHOn (fun z => (f z : EReal)) univ ∧
    ∀ z : E, ∀ y m, (y, m) ∈ B → f z ≤ m + C * ‖z - y‖ ^ 2

/-- Supremum over the constrained plurisubharmonic functions. -/
def obstacleEnvelope (B : Set (E × ℝ)) (C : ℝ) (x : E) : ℝ :=
  sSup {t : ℝ | ∃ f : E → ℝ, IsMinorant B C f ∧ t = f x}

/-- A common upper bound for centered second differences. -/
def HasUpperDifference (C : ℝ) (f : E → ℝ) : Prop :=
  ∀ x h : E, f (x + h) + f (x - h) ≤ 2 * f x + 2 * C * ‖h‖ ^ 2

/-- Every minorant lies below the envelope, provided that there is at least one constraint. The
constraint ensures that the supremum defining the envelope is over a set that is bounded above. -/
theorem IsMinorant.le_envelope (hf : IsMinorant B C f) (hne : B.Nonempty) (x : E) :
    f x ≤ obstacleEnvelope B C x := by
  obtain ⟨⟨y, m⟩, hy⟩ := hne
  apply le_csSup _ (show f x ∈ {t : ℝ | ∃ g : E → ℝ, IsMinorant B C g ∧ t = g x}
    from ⟨f, hf, rfl⟩)
  refine ⟨m + C * ‖x - y‖ ^ 2, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact hg.2.2 x y m hy

/-- If zero is a minorant and every minorant is at most `K` at the point `x`, then the envelope is
at most `K` at `x`. -/
theorem obstacleEnvelope_le (h0 : IsMinorant B C (fun _ => 0))
    (h : ∀ f : E → ℝ, IsMinorant B C f → f x ≤ K) :
    obstacleEnvelope B C x ≤ K := by
  apply csSup_le (show {t : ℝ | ∃ g : E → ℝ, IsMinorant B C g ∧ t = g x}.Nonempty
    from ⟨0, fun _ => 0, h0, rfl⟩)
  rintro _ ⟨g, hg, rfl⟩
  exact h g hg

end KahlerExtension
