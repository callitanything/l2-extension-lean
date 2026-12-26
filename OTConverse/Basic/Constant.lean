module

public import OTConverse.Basic.Implications
public import KahlerExtension.OhsawaTakegoshi.UnitReduction
public import KahlerExtension.OhsawaTakegoshi.NormalSolver

/-!
# Uniform constants

Lemma 2.1 of the converse theorem follows from the regular hyperplane
estimate and scaling. We exhibit an admissible cost. The results about
domains apply to any admissible choice.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Module KahlerExtension
open scoped NNReal

namespace OTConverse

/-- An explicit choice of extension constant, using the unit diameter
hyperplane bound and then taking a power for the codimension. -/
def otConstant (k : ℕ) (d : ℝ) : ℝ≥0 :=
  ((max 1 d.toNNReal) ^ 2 * regularHyperplaneConstant) ^ k

/-- The displayed choice is nondecreasing in the diameter bound. -/
theorem otConstant_monotone (k : ℕ) : Monotone (otConstant k) := by
  intro x y h
  unfold otConstant
  gcongr

/-- Lemma 2.1, with a constant uniform in the dimension. -/
theorem isOTConstant_otConstant : IsOTConstant otConstant := by
  refine ⟨fun k _ => (otConstant_monotone k).monotoneOn _, ?_⟩
  intro E S _ _ _ _ _ _ _ _ _ _ k hk hdim δ _ G hG hpc hdiam a L φ hp
  have hbound := IsOhsawaTakegoshiBound.of_regularHyperplane.{0}
    one_le_regularHyperplaneConstant hasRegularHyperplaneExtension_one
  exact (hbound.2 k hk hdim G hpc hG.isConnected hG.isBounded a L φ hp).mono
    (otConstant_monotone k hdiam)

/-- Every bounded pseudoconvex domain has property OT for each admissible choice. -/
theorem IsOTConstant.hasOT {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    {cost : ℕ → ℝ → ℝ≥0} (hc : IsOTConstant cost) {G : Set E}
    (hG : IsBoundedDomain G) (hpc : IsPseudoconvex G) : HasOT cost G := by
  intro φ hφ S _ _ _ _ _ k hk hdim a L _
  let : Nontrivial E := finrank_pos_iff.mp (show 0 < finrank ℂ E by omega)
  exact hc.2 k hk hdim _ hG.diam_pos G hG hpc le_rfl a L φ hφ

end OTConverse
