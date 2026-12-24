module

public import KahlerExtension.OhsawaTakegoshi.LowerLimit
public import KahlerExtension.OhsawaTakegoshi.RegularCase
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Normal coordinate of an affine hyperplane section

For the regular unit hyperplane case of Lemma 2.3. The normal coordinate
has differential of norm 1/2, so a set of diameter at most one meeting
the section lies in the half disc of the coordinate. The unscaled normal
variable is twice the coordinate.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Module Topology
open scoped ContDiff ENNReal NNReal ComplexConjugate

namespace KahlerExtension

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- Affine coordinate with differential l vanishing at a. -/
def normalCoord (a : E) (l : E →L[ℂ] ℂ) (x : E) : ℂ := l (x - a)

/-- The isometric section and its orthogonal normal coordinate. -/
def IsNormalFrame (L : S →ₗᵢ[ℂ] E) (p : E →L[ℂ] S) (l : E →L[ℂ] ℂ) (n : E) : Prop :=
  ‖n‖ = 1 ∧ ‖l‖ = 1 / 2 ∧
  (∀ y, p (L y) = y) ∧ (∀ y, l (L y) = 0) ∧
  p n = 0 ∧ l n = 1 / 2 ∧ (∀ y, inner ℂ n (L y) = 0) ∧
  ∀ x, x = L (p x) + (2 * l x) • n

/-- The normal coordinate is half the inner product with a unit normal and the
projection is the adjoint of the isometric section. A point section is allowed. -/
theorem exists_normalFrame [FiniteDimensional ℂ E] [FiniteDimensional ℂ S]
    (hdim : finrank ℂ S + 1 = finrank ℂ E) (L : S →ₗᵢ[ℂ] E) :
    ∃ p l n, IsNormalFrame L p l n := by
  let R : Submodule ℂ E := L.toLinearMap.range
  have hR : finrank ℂ R = finrank ℂ S := LinearMap.finrank_range_of_inj L.injective
  have hO : finrank ℂ Rᗮ = 1 := by
    have h := R.finrank_add_finrank_orthogonal
    omega
  obtain ⟨n, hn, hnR⟩ : ∃ n : E, ‖n‖ = 1 ∧ n ∈ Rᗮ := by
    have hne : Rᗮ ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hO
      omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨(‖v‖⁻¹ : ℂ) • v, norm_smul_inv_norm hv0, Rᗮ.smul_mem _ hv⟩
  have hnL : ∀ y, inner ℂ n (L y) = 0 := fun y =>
    Submodule.inner_left_of_mem_orthogonal (K := R) ⟨y, rfl⟩ hnR
  have hnn : inner ℂ n n = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hn]
    simp
  let Lc : S →L[ℂ] E := L.toContinuousLinearMap
  let p : E →L[ℂ] S := ContinuousLinearMap.adjoint Lc
  let l : E →L[ℂ] ℂ := (1 / 2 : ℂ) • innerSL ℂ n
  have hl : ∀ x, l x = 1 / 2 * inner ℂ n x := fun x => by simp [l]
  have hpL : ∀ y, p (L y) = y := by
    intro y
    apply ext_inner_left ℂ
    intro z
    change inner ℂ z (ContinuousLinearMap.adjoint Lc (Lc y)) = inner ℂ z y
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact L.inner_map_map z y
  have hpn : p n = 0 := by
    apply ext_inner_left ℂ
    intro z
    change inner ℂ z (ContinuousLinearMap.adjoint Lc n) = inner ℂ z 0
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    change inner ℂ (L z) n = 0
    rw [← inner_conj_symm, hnL z, map_zero]
  refine ⟨p, l, n, hn, ?_, hpL, ?_, hpn, ?_, hnL, ?_⟩
  · change ‖(1 / 2 : ℂ) • innerSL ℂ n‖ = 1 / 2
    rw [norm_smul, innerSL_apply_norm, hn]
    norm_num
  · intro y
    rw [hl, hnL, mul_zero]
  · rw [hl, hnn, mul_one]
  · intro x
    let d : E := x - L (p x) - inner ℂ n x • n
    have hdR : d ∈ Rᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨y, rfl⟩
      change inner ℂ (L y) (x - L (p x) - inner ℂ n x • n) = 0
      rw [inner_sub_right, inner_sub_right, inner_smul_right, L.inner_map_map]
      have h1 : inner ℂ y (p x) = inner ℂ (L y) x :=
        ContinuousLinearMap.adjoint_inner_right Lc y x
      have h2 : inner ℂ (L y) n = 0 := by
        rw [← inner_conj_symm, hnL y, map_zero]
      rw [h1, h2]
      ring
    have hdn : inner ℂ n d = 0 := by
      change inner ℂ n (x - L (p x) - inner ℂ n x • n) = 0
      rw [inner_sub_right, inner_sub_right, inner_smul_right, hnL, hnn]
      ring
    have hn0 : (⟨n, hnR⟩ : Rᗮ) ≠ 0 := by
      intro h
      have : n = 0 := congrArg Subtype.val h
      rw [this, norm_zero] at hn
      norm_num at hn
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hn0).mp hO ⟨d, hdR⟩
    have hcd : c • n = d := congrArg Subtype.val hc
    have hc0 : c = 0 := by
      rw [← hcd, inner_smul_right, hnn, mul_one] at hdn
      exact hdn
    have hd0 : d = 0 := by rw [← hcd, hc0, zero_smul]
    have h2l : 2 * l x = inner ℂ n x := by
      rw [hl]
      ring
    rw [h2l]
    have h3 : x - L (p x) = inner ℂ n x • n := sub_eq_zero.mp hd0
    rw [← h3]
    abel

/-- The coordinate stays in the half disc, even if the origin is far away. -/
theorem IsNormalFrame.margin {D : Set E} {a : E} {L : S →ₗᵢ[ℂ] E} {p : E →L[ℂ] S}
    {l : E →L[ℂ] ℂ} {n : E} (hfr : IsNormalFrame L p l n) (hb : Bornology.IsBounded D)
    (hd : diam D ≤ 1) (hne : (sectionMap a L ⁻¹' D).Nonempty) :
    ∀ x ∈ D, 3 / 4 ≤ discFactor (normalCoord a l) x := by
  intro x hx
  obtain ⟨y, hy⟩ := hne
  have hh : ‖x - sectionMap a L y‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact (dist_le_diam_of_mem hb hx hy).trans hd
  have he : normalCoord a l x = l (x - sectionMap a L y) := by
    rw [normalCoord, sectionMap, map_sub, map_sub, map_add, hfr.2.2.2.1 y, add_zero]
  have hn : ‖normalCoord a l x‖ ≤ 1 / 2 := by
    rw [he]
    refine (l.le_opNorm _).trans ?_
    rw [hfr.2.1]
    linarith
  unfold discFactor
  nlinarith [norm_nonneg (normalCoord a l x)]

/-- The affine coordinate `normalCoord a l` has complex derivative l at every point. -/
theorem normalCoord_hasFDerivAt (a : E) (l : E →L[ℂ] ℂ) (x : E) :
    HasFDerivAt (normalCoord a l) l x := by
  have hw : normalCoord a l = fun y => l y - l a := funext fun y => map_sub l y a
  rw [hw]
  exact (l.hasFDerivAt (x := x)).sub_const (l a)

/-- The normal coordinate of a normal frame vanishes on the affine section a + L(S). -/
theorem IsNormalFrame.normalCoord_section {a : E} {L : S →ₗᵢ[ℂ] E} {p : E →L[ℂ] S}
    {l : E →L[ℂ] ℂ} {n : E} (hf : IsNormalFrame L p l n) (y : S) :
    normalCoord a l (sectionMap a L y) = 0 := by
  simpa [normalCoord, sectionMap] using hf.2.2.2.1 y

end KahlerExtension
