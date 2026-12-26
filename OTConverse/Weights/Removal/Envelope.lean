module

public import OTConverse.Basic.Properties
public import KahlerExtension.Foundations.Plurisubharmonic.PSH
public import Mathlib.Topology.Order.LiminfLimsup

/-! # Upper semicontinuous extension from an open set -/

@[expose] public section
noncomputable section

open Set MeasureTheory Metric Filter Topology KahlerExtension
open scoped ENNReal

namespace OTConverse

section Topological

variable {E : Type} [TopologicalSpace E] {D : Set E} {φ : E → EReal}

/-- The upper limit of a function along the given set. It is minus infinity where the set does not
accumulate. -/
def upperExtension (D : Set E) (φ : E → EReal) (x : E) : EReal :=
  Filter.limsup φ (𝓝[D] x)

/-- An eventual upper bound on the original function bounds the upper extension. -/
theorem upperExtension_le_of_eventually_le {x : E} {c : EReal}
    (h : ∀ᶠ y in 𝓝[D] x, φ y ≤ c) : upperExtension D φ x ≤ c :=
  Filter.limsup_le_of_le (by isBoundedDefault) h

/-- The upper-limit extension is upper semicontinuous. -/
theorem upperSemicontinuous_upperExtension (D : Set E) (φ : E → EReal) :
    UpperSemicontinuous (upperExtension D φ) := by
  apply upperSemicontinuous_iff_isOpen_preimage.mpr
  intro c
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hx' : upperExtension D φ x < c := hx
  obtain ⟨d, hxd, hdc⟩ := EReal.exists_between_coe_real hx'
  have he : ∀ᶠ y in 𝓝[D] x, φ y < (d : EReal) :=
    Filter.eventually_lt_of_limsup_lt hxd
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
  filter_upwards [hVo.mem_nhds hxV] with y hy
  have hyb : ∀ᶠ z in 𝓝[D] y, φ z ≤ (d : EReal) := by
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨V, hVo.mem_nhds hy, ?_⟩
    intro z hz
    have hh := hsub ⟨hVU hz.1, hz.2⟩
    change φ z < (d : EReal) at hh
    exact le_of_lt hh
  exact (upperExtension_le_of_eventually_le hyb).trans_lt hdc

/-- The upper extension of a function upper semicontinuous on a set agrees with it there. -/
theorem upperExtension_eq_on (hφ : UpperSemicontinuousOn φ D) :
    EqOn (upperExtension D φ) φ D := by
  intro x hx
  have hle : upperExtension D φ x ≤ φ x := by
    exact (upperSemicontinuousWithinAt_iff_limsup_le.mp (hφ x hx))
  have hge : φ x ≤ upperExtension D φ x := by
    have hh : ∃ᶠ y in pure x, φ x ≤ φ y := Filter.frequently_pure.mpr le_rfl
    exact Filter.le_limsup_of_frequently_le (hh.filter_mono (pure_le_nhdsWithin hx)) (by isBoundedDefault)
  exact le_antisymm hle hge




/-- At a point of the original set, its value is bounded by its upper extension. -/
theorem le_upperExtension_of_mem {x : E} (hx : x ∈ D) : φ x ≤ upperExtension D φ x := by
  have hh : ∃ᶠ y in pure x, φ x ≤ φ y := Filter.frequently_pure.mpr le_rfl
  exact Filter.le_limsup_of_frequently_le (hh.filter_mono (pure_le_nhdsWithin hx)) (by isBoundedDefault)

/-- The upper extension is monotone in the set along which the limit is taken. -/
theorem upperExtension_mono_set {A B : Set E} (h : A ⊆ B) (φ : E → EReal) (x : E) :
    upperExtension A φ x ≤ upperExtension B φ x :=
  Filter.limsup_le_limsup_of_le (nhdsWithin_mono x h) (by isBoundedDefault) (by isBoundedDefault)

/-- The upper extension is the least upper semicontinuous majorant of the original data. -/
theorem upperExtension_le_of_usc_majorant {g : E → EReal} (hg : UpperSemicontinuous g)
    (h : ∀ x ∈ D, φ x ≤ g x) : ∀ x, upperExtension D φ x ≤ g x := by
  intro x
  have he : φ ≤ᶠ[𝓝[D] x] g := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact h y hy
  have hi : upperExtension D φ x ≤ Filter.limsup g (𝓝[D] x) :=
    Filter.limsup_le_limsup he (by isBoundedDefault) (by isBoundedDefault)
  exact hi.trans (upperSemicontinuousWithinAt_iff_limsup_le.mp (UpperSemicontinuousAt.upperSemicontinuousWithinAt D (hg.upperSemicontinuousAt x)))

/-- A non-bottom upper-limit value is realized by a sequence in the original set, eventually. -/
theorem upperExtension_exists_seq [FirstCountableTopology E] {x : E}
    (hx : upperExtension D φ x ≠ ⊥) :
    ∃ xs : ℕ → E, Tendsto xs atTop (𝓝 x) ∧
      (∀ᶠ n in atTop, xs n ∈ D) ∧ Tendsto (fun n => φ (xs n)) atTop (𝓝 (upperExtension D φ x)) := by
  have hn : (𝓝[D] x).NeBot := by
    by_contra h
    have he : 𝓝[D] x = ⊥ := Filter.not_neBot.mp h
    apply hx
    simp [upperExtension, he]
  let : (𝓝[D] x).NeBot := hn
  obtain ⟨xs, hv, hxs⟩ := exists_seq_tendsto_limsup (f := 𝓝[D] x) (u := φ)
    (by isBoundedDefault) (by isBoundedDefault)
  refine ⟨xs, hxs.mono_right nhdsWithin_le_nhds, hxs.eventually self_mem_nhdsWithin, ?_⟩
  exact hv

end Topological

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {D G : Set E} {φ : E → EReal}

/-- Local upper bounds on the original function imply that its upper extension is finite above on
the ambient open set. -/
theorem upperExtension_lt_top (hp : IsPSHOn φ D)
    (hb : ∀ x ∈ G \ D, ∃ U ∈ 𝓝 x, BoundedAboveOn φ (U ∩ D)) :
    ∀ x ∈ G, upperExtension D φ x < ⊤ := by
  intro x hx
  have hlocal : ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U ∩ D, φ y ≤ (M : EReal) := by
    by_cases hxD : x ∈ D
    · obtain ⟨M, hM, _⟩ := EReal.exists_between_coe_real (hp.2.1 x hxD)
      have he : ∀ᶠ y in 𝓝[D] x, φ y < (M : EReal) := hp.1 x hxD _ hM
      obtain ⟨U, hU, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
      exact ⟨U, hU, M, fun y hy => le_of_lt (hs hy)⟩
    · obtain ⟨U, hU, M, hM⟩ := hb x ⟨hx, hxD⟩
      exact ⟨U, hU, M, hM⟩
  obtain ⟨U, hU, M, hM⟩ := hlocal
  have hbound : ∀ᶠ y in 𝓝[D] x, φ y ≤ (M : EReal) := by
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    exact ⟨U, hU, hM⟩
  exact (upperExtension_le_of_eventually_le hbound).trans_lt (EReal.coe_lt_top M)

end OTConverse
