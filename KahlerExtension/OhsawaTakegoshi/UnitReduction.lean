module

public import KahlerExtension.OhsawaTakegoshi.ScaleBack
public import KahlerExtension.Foundations.Pseudoconvex.ScaleDomain
public import KahlerExtension.OhsawaTakegoshi.ReduceRegular
public import KahlerExtension.OhsawaTakegoshi.RegularConverse

/-!
# One uniform regular hyperplane estimate suffices

A constant on regular inner sets of diameter at most one gives a
bound proportional to the square of the diameter in Lemma 2.3.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

universe u

variable {r C : ℝ≥0} {d : ℝ}

/-- The regular case of the hyperplane estimate at diameter at most d with constant C is
equivalent to the general hyperplane estimate with the same d and C. -/
theorem hasRegularHyperplaneExtension_iff :
    HasRegularHyperplaneExtension.{u} d C ↔ HasHyperplaneExtension.{u} d C := by
  exact ⟨HasRegularHyperplaneExtension.all_open, HasHyperplaneExtension.regular_case⟩

/-- A hyperplane estimate with constant C at diameter at most one implies the estimate with
constant r² C at diameter at most d, for every r > 0 with d ≤ r. -/
theorem HasHyperplaneExtension.dilate (h : HasHyperplaneExtension.{u} 1 C) (hr : 0 < r)
    (hd : d ≤ (r : ℝ)) : HasHyperplaneExtension.{u} d (r ^ 2 * C) := by
  intro E S _ _ _ _ _ _ _ _ _ _ hdim D hD hb hdiam a L φ hφ
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hscaled := hD.dilate hr'
  have hbd := bounded_dilate hb hr' (hdiam.trans hd)
  let M : E →L[ℂ] E := (r : ℂ) • ContinuousLinearMap.id ℂ E
  have hM (z : E) : M z = (r : ℝ) • z := by simp [M, Complex.coe_smul]
  have hφ' : IsPSHOn (fun z => φ ((r : ℝ) • z)) ((fun z : E => (r : ℝ) • z) ⁻¹' D) := by
    change IsPSHOn (fun z => φ ((r : ℝ) • z)) {z | (r : ℝ) • z ∈ D}
    simpa [hM] using hφ.affine 0 M
  have hh := h hdim _ hscaled hbd.1 hbd.2 ((r : ℝ)⁻¹ • a) L _ hφ'
  simpa using hh.scale_back hr hdim

/-- If C ≥ 1 and the regular hyperplane estimate holds with constant C at diameter at most one,
then the estimate of Lemma 2.3 holds in every codimension k ≥ 1 with constant (max (1, diam D)²
C)^k. -/
theorem IsOhsawaTakegoshiBound.of_regularHyperplane (hC : 1 ≤ C)
    (h : HasRegularHyperplaneExtension.{u} 1 C) :
    IsOhsawaTakegoshiBound.{u} (fun k d => ((max 1 d.toNNReal) ^ 2 * C) ^ k) := by
  apply IsOhsawaTakegoshiBound.of_hyperplane (fun d => (max 1 d.toNNReal) ^ 2 * C)
  · intro d hd
    have hmax : (1 : ℝ≥0) ≤ max 1 d.toNNReal := le_max_left _ _
    have hp : (1 : ℝ≥0) ≤ (max 1 d.toNNReal) ^ 2 := one_le_pow₀ hmax
    calc
      1 = (1 : ℝ≥0) * 1 := by norm_num
      _ ≤ (max 1 d.toNNReal) ^ 2 * C := by gcongr
  · intro d hd
    have hr : (0 : ℝ≥0) < max 1 d.toNNReal := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hbound : d ≤ ((max 1 d.toNNReal : ℝ≥0) : ℝ) := by
      have hh := le_max_right (1 : ℝ≥0) d.toNNReal
      have hh' : (d.toNNReal : ℝ) ≤ ((max 1 d.toNNReal : ℝ≥0) : ℝ) := by exact_mod_cast hh
      simp [Real.toNNReal_of_nonneg hd]
    intro E S _ _ _ _ _ _ _ _ _ _ hdim D hD hb hdiam a L φ hφ
    exact HasHyperplaneExtension.dilate (HasRegularHyperplaneExtension.all_open h) hr hbound
      hdim D hD hb hdiam a L φ hφ

end KahlerExtension
