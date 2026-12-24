module

public import KahlerExtension.Foundations.Plurisubharmonic.PSH
public import KahlerExtension.Foundations.Levi.LocalLevi

/-!
# Plurisubharmonic local potentials with a prescribed Levi form

Only C² regularity on the original open set is required in Lemma 7.1.
The equality of forms is tested on all complex directions. A potential
on a neighborhood of an ambient point restricts to any affine section.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {D U V G : Set E} {q : E → E → ℝ}

/-- A plurisubharmonic extension of a real C² potential of q on D ∩ U.
The extensions of f off that intersection have no geometric meaning. -/
def HasLeviPotential (D U : Set E) (q : E → E → ℝ) : Prop :=
  ∃ (ψ : E → EReal) (f : E → ℝ), IsPSHOn ψ U ∧
    ∀ x ∈ D ∩ U, ψ x = f x ∧ ContDiffAt ℝ 2 f x ∧ ∀ v, leviValue f x v = q x v

/-- Local potentials as used in the first step of Lemma 7.1. -/
def HasLocalLeviPotentials (D G : Set E) (q : E → E → ℝ) : Prop :=
  ∀ x ∈ G, ∃ U, IsOpen U ∧ x ∈ U ∧ HasLeviPotential D U q

/-- A plurisubharmonic potential of `q` on `U` restricts to every subset `V` of `U`. -/
theorem HasLeviPotential.mono (h : HasLeviPotential D U q) (hv : V ⊆ U) :
    HasLeviPotential D V q := by
  obtain ⟨ψ, f, hψ, hf⟩ := h
  exact ⟨ψ, f, hψ.mono hv, fun x hx => hf x ⟨hx.1, hv hx.2⟩⟩

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]

/-- A plurisubharmonic potential of `q` on `U` pulls back under a complex affine map `z ↦ a + L z`
to a potential of the pulled-back form `q (a + L z) (L v)` on the preimage of `U`. -/
theorem HasLeviPotential.affine (h : HasLeviPotential D U q) (a : E) (L : S →L[ℂ] E) :
    HasLeviPotential {z | a + L z ∈ D} {z | a + L z ∈ U}
      (fun z v => q (a + L z) (L v)) := by
  obtain ⟨ψ, f, hψ, hf⟩ := h
  refine ⟨(fun z => ψ (a + L z)), (fun z => f (a + L z)), hψ.affine a L, ?_⟩
  intro z hz
  obtain ⟨heq, hdiff, hlevi⟩ := hf (a + L z) hz
  refine ⟨heq, ?_, ?_⟩
  · apply hdiff.comp z
    exact (contDiff_const.add (L.restrictScalars ℝ).contDiff).contDiffAt
  · intro v
    rw [leviValue_affine a L z v hdiff, hlevi]

/-- The existence of local plurisubharmonic potentials of `q` near the points of `G` is preserved
under pullback by a complex affine map `z ↦ a + L z`. -/
theorem HasLocalLeviPotentials.affine (h : HasLocalLeviPotentials D G q)
    (a : E) (L : S →L[ℂ] E) :
    HasLocalLeviPotentials {z | a + L z ∈ D} {z | a + L z ∈ G}
      (fun z v => q (a + L z) (L v)) := by
  intro z hz
  obtain ⟨U, hU, hzU, hpot⟩ := h (a + L z) hz
  refine ⟨{w | a + L w ∈ U}, ?_, hzU, hpot.affine a L⟩
  exact hU.preimage (continuous_const.add L.continuous)

end KahlerExtension
