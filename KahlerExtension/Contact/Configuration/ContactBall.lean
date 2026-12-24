module

public import KahlerExtension.Foundations.Levi.LeviNorm
public import KahlerExtension.Foundations.Levi.LeviRules

/-!
# A ball of contact and an open family of two-planes

For Definition 5.5 use a nonempty open family of ordered
pairs contained in admissible planes. This is the form needed for
Lemma 6.2. A removed point in dimension two provides a model.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- There are c > 0 and a nonempty open set of pairs in `E × E` such that both vectors of each pair
lie in a complex two-plane P on which the Levi form of `q` is at least c ‖v‖² at every point of `V`.
The constant c is the same for all pairs and all points. -/
def HasPositivePlanes (q : E → ℝ) (V : Set E) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ W : Set (E × E), IsOpen W ∧ W.Nonempty ∧
    ∀ f ∈ W, ∃ P : Submodule ℂ E, Module.finrank ℂ P = 2 ∧ f.1 ∈ P ∧ f.2 ∈ P ∧
      ∀ z ∈ V, ∀ v ∈ P, c * ‖v‖ ^ 2 ≤ leviValue q z v

/-- A contact configuration with a prescribed ball and defining function. -/
def IsContactBall (U G : Set E) (p : E) (r : ℝ) (q : E → ℝ) : Prop :=
  p ∈ U ∧ p ∉ G ∧ 0 < r ∧ closedBall p r ⊆ U ∧
  (∀ z ∈ closedBall p r, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ q y) ∧
  0 < q p ∧ (∀ z ∈ sphere p r, z ∉ G → q z < 0) ∧
  HasPositivePlanes q (closedBall p r)

/-- An example in dimension two: for the complement of the origin, the unit ball about the origin
with the function 1 + |z|² is a contact ball. -/
theorem isContactBall_puncture (h : Module.finrank ℂ E = 2) :
    IsContactBall univ ({0}ᶜ : Set E) 0 1 (fun z => 1 + ‖z‖ ^ 2) := by
  have hn (z : E) : ContDiffAt ℝ ∞ (fun z : E => ‖z‖ ^ 2) z :=
    (contDiffAt_id : ContDiffAt ℝ ∞ (fun z : E => z) z).norm_sq ℂ
  have hl (z v : E) : leviValue (fun z : E => 1 + ‖z‖ ^ 2) z v = ‖v‖ ^ 2 := by
    rw [leviValue_add (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : E => (1 : ℝ)) z)
      ((hn z).of_le (by simp)) v, leviValue_const]
    simpa using leviValue_norm_sub_sq (0 : E) z v
  refine ⟨mem_univ _, ?_, by norm_num, subset_univ _, ?_, by norm_num, ?_, ?_⟩
  · simp
  · intro z hz
    exact Filter.Eventually.of_forall (fun y => contDiffAt_const.add (hn y))
  · intro z hz hnot
    have hz0 : z = 0 := by simpa using hnot
    subst z
    simp at hz
  · refine ⟨1, by norm_num, univ, isOpen_univ, univ_nonempty, ?_⟩
    intro f hf
    refine ⟨⊤, ?_, by simp, by simp, ?_⟩
    · simpa using h
    · intro z hz v hv
      rw [hl]
      simp

end KahlerExtension
