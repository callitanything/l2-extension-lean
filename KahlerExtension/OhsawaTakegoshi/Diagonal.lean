module

public import Mathlib.Topology.Sequences

/-!
# Simultaneous extraction of subsequences

For the exhaustion in Lemma 2.3, a property on each member
of a countable family can be achieved on a common subsequence.
Only the tail needs to be a subsequence of each fixed row.
-/

public section

noncomputable section

open Set Filter Topology

namespace KahlerExtension

/-- Diagonal extraction for countably many properties P k of index sequences. Assume that every
strictly increasing sequence has a subsequence satisfying P k, and that P k passes from σ to
every strictly increasing τ whose n-th term is, for all large n, of the form σ m with m ≥ n. Then
one strictly increasing sequence satisfies all P k. -/
theorem simultaneous_subsequence {P : ℕ → (ℕ → ℕ) → Prop}
    (step : ∀ k : ℕ, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ P k (σ ∘ τ))
    (tail : ∀ k : ℕ, ∀ σ τ : ℕ → ℕ, StrictMono σ → StrictMono τ → P k σ →
      (∀ᶠ n in atTop, ∃ m ≥ n, τ n = σ m) → P k τ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k, P k σ := by
  classical
  let next : ℕ → {σ : ℕ → ℕ // StrictMono σ} → {τ : ℕ → ℕ // StrictMono τ} :=
    fun k σ => ⟨(step k σ.1 σ.2).choose, (step k σ.1 σ.2).choose_spec.1⟩
  let row : ℕ → {σ : ℕ → ℕ // StrictMono σ} := Nat.rec ⟨id, strictMono_id⟩
    (fun k σ => ⟨σ.1 ∘ (next k σ).1, σ.2.comp (next k σ).2⟩)
  have hrow (k : ℕ) : P k (row (k + 1)).1 := by
    change P k ((row k).1 ∘ (next k (row k)).1)
    exact (step k (row k).1 (row k).2).choose_spec.2
  have hnest : ∀ i j : ℕ, i ≤ j → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      (row j).1 = (row i).1 ∘ τ := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, by ext n; rfl⟩
    | succ j hij ih =>
      obtain ⟨τ, hτ, he⟩ := ih
      refine ⟨τ ∘ (next j (row j)).1, hτ.comp (next j (row j)).2, ?_⟩
      change (row j).1 ∘ (next j (row j)).1 = _
      rw [he]
      rfl
  let σ : ℕ → ℕ := fun n => (row (n + 1)).1 n
  have hσ : StrictMono σ := by
    apply strictMono_nat_of_lt_succ
    intro n
    change (row (n + 1)).1 n < (row (n + 2)).1 (n + 1)
    change (row (n + 1)).1 n < (row (n + 1)).1 ((next (n + 1) (row (n + 1))).1 (n + 1))
    apply (row (n + 1)).2
    exact lt_of_lt_of_le (Nat.lt_succ_self n) ((next (n + 1) (row (n + 1))).2.id_le (n + 1))
  refine ⟨σ, hσ, ?_⟩
  intro k
  apply tail k (row (k + 1)).1 σ (row (k + 1)).2 hσ (hrow k)
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨τ, hτ, he⟩ := hnest (k + 1) (n + 1) (by omega)
  refine ⟨τ n, hτ.id_le n, ?_⟩
  change (row (n + 1)).1 n = (row (k + 1)).1 (τ n)
  rw [he]
  rfl

end KahlerExtension
