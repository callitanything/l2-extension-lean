module

public import KahlerExtension.OhsawaTakegoshi.FrameVolume
public import KahlerExtension.OhsawaTakegoshi.FrameCutoff
public import KahlerExtension.OhsawaTakegoshi.FrameConcentration
public import KahlerExtension.Foundations.Pseudoconvex.SublevelPC

/-!
# The regular unit hyperplane case from the normal solution estimate

For Lemma 2.3. The frame, the Euclidean volume in the frame, the cutoff
of the datum and the concentration on inner sets are proved here. The
weighted estimate for the normal equation on regular strict sublevels is
a hypothesis in this file. It is proved in `KahlerExtension.OhsawaTakegoshi.NormalSolver`.
The constant 16π is not sharp.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Module Topology
open scoped ContDiff ENNReal NNReal ComplexConjugate

namespace KahlerExtension

universe u

/-- The analytic estimate for the normal equation on regular strict sublevels,
for every exponent. The library proves it as `hasDiscSolutions_of_isRegularStrictSublevel`.
The theorems below take it as a hypothesis, so they do not depend on the vendored libraries. -/
def HasNormalSolver (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ (D : Set E), IsRegularStrictSublevel D →
    ∀ (u : E → ℝ), ContDiff ℝ ∞ u →
    (∀ z ∈ closure D, ∀ v : E, v ≠ 0 → 0 < leviValue u z v) →
    ∀ (a : E) (l : E →L[ℂ] ℂ), ‖l‖ = 1 / 2 →
    (∀ x ∈ D, 3 / 4 ≤ discFactor (normalCoord a l) x) →
    HasDiscSolutions (complexVolume E) D (normalCoord a l) u l

variable {E S : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] [MeasurableSpace S] [BorelSpace S]

/-- A continuous datum of zero weighted mass vanishes on the open set. -/
theorem eqOn_zero_of_weightedIntegral_eq_zero {X : Set S} {f : S → ℂ} {u : S → ℝ}
    (ho : IsOpen X) (hf : ContinuousOn f X) (hu : Continuous u)
    (hz : weightedIntegral (complexVolume S) X f (fun z => (u z : EReal)) = 0) :
    EqOn f 0 X := by
  have hm := aemeasurable_weightedDensity (μ := complexVolume S) ho hf
    (φ := fun z => (u z : EReal)) ((continuous_coe_real_ereal.comp hu).upperSemicontinuous.upperSemicontinuousOn X)
  have he := (lintegral_eq_zero_iff' hm).mp hz
  apply Measure.eqOn_open_of_ae_eq (μ := complexVolume S) _ ho hf continuousOn_const
  filter_upwards [he] with x hx
  change weightedDensity (f x) (u x : EReal) = 0 at hx
  rw [weightedDensity_coe, ENNReal.ofReal_eq_zero] at hx
  by_contra h
  change f x ≠ 0 at h
  exact hx.not_gt (mul_pos (pow_pos (norm_pos_iff.mpr h) 2) (Real.exp_pos _))

/-- The cutoff error has a factor w. Solving for its coefficient suffices. -/
theorem IsNormalFrame.exists_seed {D : Set E} {a : E} {L : S →ₗᵢ[ℂ] E} {p : E →L[ℂ] S}
    {l : E →L[ℂ] ℂ} {n : E} {u : E → ℝ} {W : Set S} {f : S → ℂ}
    (hfr : IsNormalFrame L p l n) (hD : IsRegularStrictSublevel D)
    (hu : ContDiff ℝ ∞ u) (hW : IsOpen W) (hDW : sectionMap a L ⁻¹' closure D ⊆ W)
    (hf : DifferentiableOn ℂ f W)
    (hs : HasDiscSolutions (complexVolume E) D (normalCoord a l) u l) :
    ∃ F : E → ℂ, DifferentiableOn ℂ F D ∧ EqOn (F ∘ sectionMap a L) f (sectionMap a L ⁻¹' D) := by
  obtain ⟨h, b, hh, he, hb, ht, hm, heq⟩ := hfr.exists_cutoff hD hu hW hDW hf
  obtain ⟨G, hg, hgbar, _, _⟩ := hs 0 b hb ht hm
  refine ⟨fun z => h z - normalCoord a l z * G z, ?_, ?_⟩
  · intro x hx
    have hd := (normalCoord_hasFDerivAt a l x).differentiableAt
    have hgx := (hg.differentiableOn (by simp) x hx).differentiableAt (hD.isOpen.mem_nhds hx)
    have hhx := (hh.differentiableOn (by simp) x hx).differentiableAt (hD.isOpen.mem_nhds hx)
    apply DifferentiableAt.differentiableWithinAt
    apply hol_sub_of_barD_eq hhx ((hd.restrictScalars ℝ).mul hgx)
    intro v
    change barD h x v = barD (fun z => normalCoord a l z * G z) x v
    rw [barD_mul (hd.restrictScalars ℝ) hgx, barD_eq_zero hd, hgbar x hx, heq x hx v]
    ring
  · intro y hy
    change h (sectionMap a L y) - normalCoord a l (sectionMap a L y) * G (sectionMap a L y) = f y
    rw [hfr.normalCoord_section, zero_mul, sub_zero]
    exact he hy

/-- The regular hyperplane estimate at diameter at most one with constant 16π,
assuming only the normal solution estimate. -/
theorem hasRegularHyperplaneExtension_of_normalSolver
    (h : ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E], HasNormalSolver.{u} E) :
    HasRegularHyperplaneExtension.{u} 1 regularHyperplaneConstant := by
  intro E S _ _ _ _ _ _ _ _ _ _ hdim D hD hd a L u hu hl W hW hDW f hf hfin
  let X := sectionMap a L ⁻¹' D
  let A := weightedIntegral (complexVolume S) X f (fun y => (u (sectionMap a L y) : EReal))
  have hX : IsOpen X := hD.isOpen.preimage (sectionMap_isometry a L).continuous
  have hfX : ContinuousOn f X := hf.continuousOn.mono fun _ hy => hDW (subset_closure hy)
  by_cases hz : A = 0
  · have hf0 := eqOn_zero_of_weightedIntegral_eq_zero hX hfX
      (hu.continuous.comp (sectionMap_isometry a L).continuous) hz
    exact ⟨0, differentiableOn_const 0, (fun _ hy => (hf0 hy).symm), by simp [weightedIntegral]⟩
  have hne : X.Nonempty := by
    by_contra hn
    exact hz (by simp [A, Set.not_nonempty_iff_eq_empty.mp hn, weightedIntegral])
  obtain ⟨p, l, n, hfr⟩ := exists_normalFrame hdim L
  have ha := hfr.margin hD.isBounded hd hne
  have h5 := h E
  have hs := h5 D hD u hu hl a l hfr.2.1 ha
  obtain ⟨F, hF, he⟩ := hfr.exists_seed hD hu hW hDW hf hs
  have hp : IsPSHOn (fun z => (u z : EReal)) D := by
    apply isPSHOn_of_levi (hu.of_le (by norm_num))
    intro z hz v
    by_cases hv : v = 0
    · subst v
      simp [leviValue, secondReal]
    · exact (hl z (subset_closure hz) v hv).le
  have hB : (regularHyperplaneConstant : ℝ≥0∞) * A < ⊤ := ENNReal.mul_lt_top (by simp) hfin
  apply exists_extension_of_power_bounds (ι := sectionMap a L) hD.isPseudoconvex
    hu.continuous.continuousOn hp (fun x _ => normalCoord_hasFDerivAt a l x)
    hfr.normalCoord_section (by norm_num : (0 : ℝ) < 3 / 4) ha hB
  · intro V hv hi
    exact h5 V hv u hu (fun x hx => hl x (subset_closure (hi hx))) a l hfr.2.1
      (fun x hx => ha x (hi (subset_closure hx)))
  · intro V hv hi
    obtain ⟨m, hm⟩ := hfr.exists_concentration (hfr.measurePreserving a) hD ha hu hF he
      (pos_of_ne_zero hz) hfin hv hi
    exact ⟨m, F, hF.mono (subset_closure.trans hi),
      fun _ hy => he (hi (subset_closure hy)), hm⟩

/-- The constant 16π is at least one. -/
theorem one_le_regularHyperplaneConstant : 1 ≤ regularHyperplaneConstant := by
  have hp : 2 ≤ Real.pi.toNNReal := by
    simpa using Real.toNNReal_mono Real.two_le_pi
  exact le_trans (by norm_num : (1 : ℝ≥0) ≤ 16 * 2) (by unfold regularHyperplaneConstant; gcongr)

end KahlerExtension
