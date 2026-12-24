module

public import KahlerExtension.OhsawaTakegoshi.Normal
public import KahlerExtension.OhsawaTakegoshi.TruncatedFamily
public import KahlerExtension.OhsawaTakegoshi.Diagonal

/-!
# Holomorphic limits on increasing open sets

Use the diagonal lemma and local square-integral bounds to obtain
one holomorphic limit across an exhaustion in Lemma 2.3.
-/

public section

noncomputable section

open Set MeasureTheory Metric Filter Topology Module
open scoped ContDiff ENNReal NNReal

namespace KahlerExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {φ : E → EReal}
  {F : ℕ → E → ℂ} {A : ℝ≥0∞} {Dₙ : ℕ → Set E}

/-- Let Dₙ be increasing open sets and φ plurisubharmonic on their union. If Fₙ is holomorphic on
Dₙ with weighted integral over Dₙ at most a fixed finite A, then a subsequence converges
pointwise on the union to a holomorphic function. -/
theorem holomorphic_subseq_of_exhaustion (ho : ∀ n, IsOpen (Dₙ n)) (hm : Monotone Dₙ)
    (hp : IsPSHOn φ (⋃ n, Dₙ n)) (ha : A < ⊤)
    (hf : ∀ n, DifferentiableOn ℂ (F n) (Dₙ n))
    (hb : ∀ n, weightedIntegral μ (Dₙ n) (F n) φ ≤ A) :
    ∃ (σ : ℕ → ℕ) (f : E → ℂ), StrictMono σ ∧ DifferentiableOn ℂ f (⋃ n, Dₙ n) ∧
      ∀ x ∈ ⋃ n, Dₙ n, Tendsto (fun n => F (σ n) x) atTop (𝓝 (f x)) := by
  classical
  let P : ℕ → (ℕ → ℕ) → Prop := fun k σ =>
    ∃ f : E → ℂ, DifferentiableOn ℂ f (Dₙ k) ∧
      ∀ x ∈ Dₙ k, Tendsto (fun n => F (σ n) x) atTop (𝓝 (f x))
  have hstep (k : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ P k (σ ∘ τ) := by
    let H : ℕ → E → ℂ := fun n => F (σ (k + n))
    have hindex (n : ℕ) : k ≤ σ (k + n) := le_trans (Nat.le_add_right k n) (hσ.id_le _)
    have hh (n : ℕ) : DifferentiableOn ℂ (H n) (Dₙ k) := (hf _).mono (hm (hindex n))
    have hφ : IsPSHOn φ (Dₙ k) := hp.mono (subset_iUnion Dₙ k)
    have hbound (n : ℕ) : weightedIntegral μ (Dₙ k) (H n) (truncateWeight φ n) ≤ A :=
      (weightedIntegral_truncate_le μ (Dₙ k) (H n) φ n).trans
        ((weightedIntegral_mono_set (hm (hindex n))).trans (hb _))
    have hlocal := locallyBoundedFamily_of_truncations (ho k) hh hφ ha hbound
    obtain ⟨τ, f, hτ, hf', hconv⟩ := hlocal.holomorphic_subseq (ho k) hh
    refine ⟨fun n => k + τ n, ?_, f, hf', ?_⟩
    · intro a b hab
      exact Nat.add_lt_add_left (hτ hab) k
    ·
      intro x hx
      exact hconv x hx
  have htail (k : ℕ) (σ τ : ℕ → ℕ) (_ : StrictMono σ) (_ : StrictMono τ)
      (hσ : P k σ) (ht : ∀ᶠ n in atTop, ∃ m ≥ n, τ n = σ m) : P k τ := by
    obtain ⟨f, hf', hlim⟩ := hσ
    refine ⟨f, hf', ?_⟩
    intro x hx
    apply tendsto_def.mpr
    intro V hV
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hlim x hx).eventually hV)
    filter_upwards [ht, eventually_ge_atTop N] with n hn hnN
    obtain ⟨m, hmn, he⟩ := hn
    change F (τ n) x ∈ V
    rw [he]
    exact hN m (le_trans hnN hmn)
  obtain ⟨σ, hσ, hP⟩ := simultaneous_subsequence hstep htail
  choose g hg hglim using hP
  let Ω := ⋃ n, Dₙ n
  let f : E → ℂ := fun x => if hx : x ∈ Ω then g (Classical.choose (mem_iUnion.mp hx)) x else 0
  have heq (k : ℕ) (x : E) (hx : x ∈ Dₙ k) : f x = g k x := by
    have hxΩ : x ∈ Ω := mem_iUnion.mpr ⟨k, hx⟩
    have hchosen : x ∈ Dₙ (Classical.choose (mem_iUnion.mp hxΩ)) := Classical.choose_spec (mem_iUnion.mp hxΩ)
    have hh := tendsto_nhds_unique (hglim _ x hchosen) (hglim k x hx)
    simpa [f, hxΩ] using hh
  refine ⟨σ, f, hσ, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    have hh : f =ᶠ[𝓝 x] g k := by
      filter_upwards [(ho k).mem_nhds hk] with y hy
      exact heq k y hy
    exact ((hg k x hk).differentiableAt ((ho k).mem_nhds hk)).congr_of_eventuallyEq hh |>.differentiableWithinAt
  · intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    rw [heq k x hk]
    exact hglim k x hk

end KahlerExtension
