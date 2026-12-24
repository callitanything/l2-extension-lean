module

public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Lipschitz products with a holomorphic factor

For the integration by parts in Lemma 3.1(b) of the manuscript, the original
holomorphic function is only defined on an open set. Its values off that set
are irrelevant after multiplying by a cutoff with support inside the set.
-/

public section

open Set Metric Topology
open Filter
open scoped NNReal

namespace KahlerExtension

section

variable {E : Type*} [MetricSpace E] [ProperSpace E]

/-- A locally Lipschitz function with compact support on a proper metric space is Lipschitz. -/
theorem lipschitzWith_of_compact_support {F : Type*} [NormedAddCommGroup F]
    {f : E → F} (hf : LocallyLipschitz f) (hc : HasCompactSupport f) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  have hs : IsCompact (cthickening 1 (tsupport f)) := hc.cthickening
  obtain ⟨K, hK⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  obtain ⟨B, hBpos, hB⟩ := (hc.image hf.continuous).isBounded.exists_pos_norm_le
  have hbound (x : E) : ‖f x‖ ≤ B := by
    by_cases hx : x ∈ tsupport f
    · exact hB _ ⟨x, hx, rfl⟩
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_of_lt hBpos
  let L : ℝ≥0 := ⟨2 * B, by positivity⟩
  refine ⟨max K L, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro x y
  by_cases hxy : dist x y < 1
  · by_cases hx : x ∈ cthickening 1 (tsupport f)
    · by_cases hy : y ∈ cthickening 1 (tsupport f)
      · exact (hK.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left K L) dist_nonneg)
      · have hfx : f x = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hxs
          apply hy
          exact thickening_subset_cthickening 1 _ (mem_thickening_iff.mpr ⟨x, hxs, by simpa [dist_comm] using hxy⟩)
        have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport (fun hys => hy (self_subset_cthickening (tsupport f) hys))
        simp only [hfx, hfy, dist_self]
        positivity
    · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport (fun hxs => hx (self_subset_cthickening (tsupport f) hxs))
      have hfy : f y = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hys
        apply hx
        exact thickening_subset_cthickening 1 _ (mem_thickening_iff.mpr ⟨y, hys, hxy⟩)
      simp only [hfx, hfy, dist_self]
      positivity
  · have hdist : 1 ≤ dist x y := le_of_not_gt hxy
    have hnorm : dist (f x) (f y) ≤ 2 * B := by
      rw [dist_eq_norm]
      calc
        ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
        _ ≤ 2 * B := by linarith [hbound x, hbound y]
    calc
      dist (f x) (f y) ≤ 2 * B := hnorm
      _ ≤ (L : ℝ) * dist x y := by
        change 2 * B ≤ (2 * B) * dist x y
        nlinarith
      _ ≤ ((max K L : ℝ≥0) : ℝ) * dist x y := mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right K L) dist_nonneg

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set E} {h : E → ℂ}

/-- A holomorphic function on an open set is locally Lipschitz there. -/
theorem locallyLipschitzOn_of_holomorphic (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) : LocallyLipschitzOn U h := by
  intro x hx
  have hcont : ContinuousAt h x := (hh.continuousOn x hx).continuousAt (hU.mem_nhds hx)
  have hn : U ∩ h ⁻¹' ball (h x) 1 ∈ 𝓝 x :=
    inter_mem (hU.mem_nhds hx) (hcont (ball_mem_nhds _ zero_lt_one))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hn
  let C : ℝ≥0 := ⟨2 / (r / 2), by positivity⟩
  refine ⟨C, ball x (r / 4), ?_, ?_⟩
  · exact nhdsWithin_le_nhds (ball_mem_nhds x (by positivity))
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro a ha b hb
    have hanear : dist (h a) (h x) < 1 := (hrsub (by simp only [mem_ball] at ha ⊢; linarith)).2
    have hsub : ball a (r / 2) ⊆ U := by
      intro z hz
      apply (hrsub ?_).1
      have ht := dist_triangle z a x
      simp only [mem_ball] at hz ha ⊢
      linarith
    have hmaps : MapsTo h (ball a (r / 2)) (closedBall (h a) 2) := by
      intro z hz
      have hzx : dist z x < r := by
        have ht := dist_triangle z a x
        simp only [mem_ball] at hz ha
        linarith
      have hzh : dist (h z) (h x) < 1 := (hrsub hzx).2
      have ht := dist_triangle (h z) (h x) (h a)
      simp only [mem_closedBall]
      rw [dist_comm (h x) (h a)] at ht
      linarith
    have hb' : b ∈ ball a (r / 2) := by
      have ht := dist_triangle b x a
      simp only [mem_ball] at ha hb ⊢
      rw [dist_comm x a] at ht
      linarith
    have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hh.mono hsub) hmaps hb'
    change dist (h a) (h b) ≤ (2 / (r / 2)) * dist a b
    simpa only [dist_comm] using he

/-- If `g` is locally Lipschitz with closed support inside the open set `U`, and `h` is
holomorphic on `U`, then the product `g h` is locally Lipschitz on the whole space. The values of
`h` outside `U` are arbitrary. -/
theorem locallyLipschitz_mul_of_tsupport_subset {g : E → ℂ}
    (hg : LocallyLipschitz g) (hs : tsupport g ⊆ U)
    (hU : IsOpen U) (hh : DifferentiableOn ℂ h U) :
    LocallyLipschitz (fun x => g x * h x) := by
  intro x
  by_cases hx : x ∈ U
  · have hmul : LocallyLipschitz (fun p : ℂ × ℂ => p.1 * p.2) :=
      (contDiff_mul : ContDiff ℂ 1 (fun p : ℂ × ℂ => p.1 * p.2)).locallyLipschitz
    have hp : LocallyLipschitzOn U (fun x => g x * h x) :=
      locallyLipschitzOn_iff_restrict.mpr (hmul.comp
        (hg.locallyLipschitzOn.restrict.prodMk (locallyLipschitzOn_of_holomorphic hU hh).restrict))
    obtain ⟨K, t, ht, hKt⟩ := hp hx
    exact ⟨K, t, by rwa [hU.nhdsWithin_eq hx] at ht, hKt⟩
  · have hx' : x ∉ tsupport g := fun hm => hx (hs hm)
    refine ⟨0, (tsupport g)ᶜ, (isClosed_tsupport g).isOpen_compl.mem_nhds hx', ?_⟩
    intro a ha b hb
    have hga := image_eq_zero_of_notMem_tsupport ha
    have hgb := image_eq_zero_of_notMem_tsupport hb
    simp [hga, hgb]

/-- Let `h` be holomorphic on `B ∩ D` for open sets `B` and `D`, let `χ` be Lipschitz with closed
support in `D`, and let `ψ` be locally Lipschitz with compact support in `B`. The product `χ ψ h`
has compact support and is Lipschitz on the whole space. -/
theorem lipschitz_cutoff_product [ProperSpace E] {D B : Set E}
    (hD : IsOpen D) (hB : IsOpen B) (hh : DifferentiableOn ℂ h (B ∩ D))
    {χ : E → ℝ} {K : ℝ≥0} (hχ : LipschitzWith K χ) (hs : tsupport χ ⊆ D)
    {ψ : E → ℂ} (hψ : LocallyLipschitz ψ) (hc : HasCompactSupport ψ)
    (ht : tsupport ψ ⊆ B) :
    HasCompactSupport (fun x => (χ x : ℂ) * ψ x * h x) ∧
      ∃ L : ℝ≥0, LipschitzWith L (fun x => (χ x : ℂ) * ψ x * h x) := by
  have hcast : LocallyLipschitz (fun x => (χ x : ℂ)) := hχ.ofReal.locallyLipschitz
  let g : E → ℂ := fun x => (χ x : ℂ) * ψ x
  have hmul : LocallyLipschitz (fun p : ℂ × ℂ => p.1 * p.2) :=
    (contDiff_mul : ContDiff ℂ 1 (fun p : ℂ × ℂ => p.1 * p.2)).locallyLipschitz
  have hg : LocallyLipschitz g := hmul.comp (hcast.prodMk hψ)
  have hcastSupp : tsupport (fun x => (χ x : ℂ)) ⊆ tsupport χ := by
    exact tsupport_comp_subset (show ((0 : ℝ) : ℂ) = 0 by simp) χ
  have hgs : tsupport g ⊆ B ∩ D := by
    intro x hx
    exact ⟨ht (tsupport_mul_subset_right hx), hs (hcastSupp (tsupport_mul_subset_left hx))⟩
  have hgc : HasCompactSupport g := hc.of_isClosed_subset (isClosed_tsupport g) tsupport_mul_subset_right
  have hprod : LocallyLipschitz (fun x => g x * h x) :=
    locallyLipschitz_mul_of_tsupport_subset hg hgs (hB.inter hD) hh
  have hprodc : HasCompactSupport (fun x => g x * h x) :=
    hgc.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left
  exact ⟨hprodc, lipschitzWith_of_compact_support hprod hprodc⟩

end KahlerExtension
