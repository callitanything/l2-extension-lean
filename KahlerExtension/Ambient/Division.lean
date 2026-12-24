module

public import KahlerExtension.Ambient.HolExtension
public import KahlerExtension.Foundations.Weak.ConnectedIdentity

/-!
# Holomorphic division and uniqueness of the ambient domain

The division data in Lemma 6.4 are holomorphic coefficients
of linear coordinate differences. An arbitrary finite list of continuous
linear forms suffices for this implication. The analytic division
theorem is a separate input.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D G Ω : Set E} {y : E}

/-- There are finitely many continuous linear forms L_j on `E` and holomorphic functions a_j on `Ω`
such that ∑ L_j(z - y) a_j(z) = 1 for every z in `Ω`. Such an identity shows that `y` does not lie
in `Ω`, see `HasDivisionAt.notMem`. -/
def HasDivisionAt (Ω : Set E) (y : E) : Prop :=
  ∃ (m : ℕ) (L : Fin m → E →L[ℂ] ℂ) (a : Fin m → E → ℂ),
    (∀ j, DifferentiableOn ℂ (a j) Ω) ∧
    ∀ z ∈ Ω, ∑ j, L j (z - y) * a j z = 1

/-- A point with a division identity on `Ω` does not lie in `Ω`: at the point `y` itself the left
side of the identity is zero. -/
theorem HasDivisionAt.notMem (h : HasDivisionAt Ω y) : y ∉ Ω := by
  intro hy
  obtain ⟨m, L, a, ha, hid⟩ := h
  have hh := hid y hy
  simp at hh

/-- Let `D` be a nonempty open subset of both `Ω` and the connected open set `G`, and suppose that
every holomorphic function on `D` extends to `G`. Then a division identity at `y` on `Ω` gives one
on `G`, with the same linear forms. The identity continues from `D` to `G` by the identity
theorem. No inclusion between `Ω` and `G` is assumed. -/
theorem HasDivisionAt.extend_of_connected (h : HasDivisionAt Ω y)
    (hD : IsOpen D) (hne : D.Nonempty) (hDΩ : D ⊆ Ω) (hDG : D ⊆ G)
    (hG : IsOpen G) (hc : IsPreconnected G) (hext : ExtendsHolomorphic D G) :
    HasDivisionAt G y := by
  classical
  obtain ⟨m, L, a, ha, hid⟩ := h
  choose b hb hba using fun j => hext (a j) ((ha j).mono hDΩ)
  refine ⟨m, L, b, hb, ?_⟩
  have hf : DifferentiableOn ℂ (fun z => ∑ j, L j (z - y) * b j z) G := by
    apply DifferentiableOn.fun_sum
    intro j hj
    exact (((L j).differentiable.comp (differentiable_id.sub (differentiable_const y))).differentiableOn).mul (hb j)
  apply eqOn_of_agreement_open hG hc hf (differentiableOn_const 1) hD hne hDG
  intro z hz
  simp only [hba _ hz]
  exact hid z (hDΩ hz)

/-- Let `D` be a nonempty open subset of both `Ω` and the connected open set `G`, and suppose that
every holomorphic function on `D` extends to `G`. If `Ω` has a division identity at every point
outside `Ω`, then `G ⊆ Ω`. -/
theorem ExtendsHolomorphic.subset_of_hasDivisionAt (hext : ExtendsHolomorphic D G)
    (hD : IsOpen D) (hne : D.Nonempty) (hDΩ : D ⊆ Ω) (hDG : D ⊆ G)
    (hG : IsOpen G) (hc : IsPreconnected G) (hdiv : ∀ w ∉ Ω, HasDivisionAt Ω w) :
    G ⊆ Ω := by
  intro w hw
  by_contra hwΩ
  exact (hdiv w hwΩ).extend_of_connected hD hne hDΩ hDG hG hc hext |>.notMem hw

end KahlerExtension
