module

public import KahlerExtension.OhsawaTakegoshi.NormalFrame
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Euclidean volume in a normal frame

For the regular unit hyperplane case of Lemma 2.3. The product of the
section volume and the area of the unscaled normal variable is the
ambient volume.
-/

public section

noncomputable section

open Set MeasureTheory Metric Module Topology
open scoped ContDiff ENNReal NNReal ComplexConjugate

namespace KahlerExtension

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] [MeasurableSpace S] [BorelSpace S]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℂ S] [MeasurableSpace S] [BorelSpace S] in
/-- A normal frame identifies the Hilbert sum of the section and the normal
line with the ambient space. -/
theorem IsNormalFrame.exists_isometryEquiv {L : S →ₗᵢ[ℂ] E} {p : E →L[ℂ] S}
    {l : E →L[ℂ] ℂ} {n : E} (hfr : IsNormalFrame L p l n) :
    ∃ T : WithLp 2 (S × ℂ) ≃ₗᵢ[ℂ] E, ∀ z : S × ℂ, T (WithLp.toLp 2 z) = L z.1 + z.2 • n := by
  obtain ⟨hn, -, -, -, -, -, hnL, hx⟩ := hfr
  let T₀ : WithLp 2 (S × ℂ) →ₗ[ℂ] E :=
    (L.toLinearMap.coprod (LinearMap.toSpanSingleton ℂ E n)).comp
      (WithLp.linearEquiv 2 ℂ (S × ℂ)).toLinearMap
  have hT : ∀ z, T₀ z = L z.fst + z.snd • n := fun _ => rfl
  have hnorm : ∀ z, ‖T₀ z‖ = ‖z‖ := by
    intro z
    have ho : inner ℂ (L z.fst) (z.snd • n) = 0 := by
      rw [inner_smul_right, ← inner_conj_symm, hnL, map_zero, mul_zero]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hT, WithLp.prod_norm_sq_eq_of_L2,
      norm_add_sq (𝕜 := ℂ), ho, L.norm_map, norm_smul, hn]
    simp
  have hsurj : Function.Surjective T₀ := fun x =>
    ⟨WithLp.toLp 2 (p x, 2 * l x), (hx x).symm⟩
  exact ⟨LinearIsometryEquiv.ofSurjective ⟨T₀, hnorm⟩ hsurj, fun _ => rfl⟩

/-- Euclidean change of variables before rescaling the normal variable. -/
theorem IsNormalFrame.measurePreserving (a : E) {L : S →ₗᵢ[ℂ] E} {p : E →L[ℂ] S}
    {l : E →L[ℂ] ℂ} {n : E} (hfr : IsNormalFrame L p l n) :
    MeasurePreserving (fun z : S × ℂ => sectionMap a L z.1 + z.2 • n)
      ((complexVolume S).prod (complexVolume ℂ)) (complexVolume E) := by
  let : InnerProductSpace ℝ S := InnerProductSpace.rclikeToReal ℂ S
  let : InnerProductSpace ℝ ℂ := InnerProductSpace.rclikeToReal ℂ ℂ
  obtain ⟨T, hT⟩ := hfr.exists_isometryEquiv
  have hlp : MeasurePreserving (WithLp.toLp 2 : S × ℂ → WithLp 2 (S × ℂ))
      ((complexVolume S).prod (complexVolume ℂ)) (complexVolume (WithLp 2 (S × ℂ))) := by
    exact WithLp.volume_preserving_toLp S ℂ
  convert (complexVolume_preserving a T).comp hlp using 1
  funext z
  simp only [Function.comp_apply, hT, sectionMap, add_assoc]

end KahlerExtension
