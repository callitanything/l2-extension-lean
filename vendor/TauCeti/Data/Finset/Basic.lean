/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Data/Finset/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NoncommRing
import Mathlib.Data.Set.PowersetCard

/-!
# Finite-set infrastructure

* `Finset.instNonemptySubtypeNonempty` gives a nonempty finite subset of a nonempty type.
* `Finset.exists_nat_prod_lt` bounds both coordinates of a finite set of pairs of
  natural numbers.
* `Finset.exists_perm_eqOn_le_apply` gives a permutation of `ℕ` fixing one finite set pointwise
  and carrying a disjoint one past any bound, and `Finset.exists_perm_prod_fix_and_le` gives a
  permutation of `ℕ` fixing every index of `tA ⊆ S ×ˢ S` and moving both coordinates of every
  index of `tB ⊆ S' ×ˢ S'` past a bound, for disjoint `S` and `S'`.
* `TauCeti.product_union_eq_union_product` rearranges a union of products of finsets.
* `TauCeti.card_nonempty_finset` gives the `Nat.card` of the nonempty finsets of a type, counting
  them when the type is finite.
* `TauCeti.card_even_card_finset` and `TauCeti.card_odd_card_finset` count the finsets of a
  nonempty finite type by the parity of their cardinality: each parity accounts for exactly half
  of them.
* `Finset.filter_lt_eq_insert_of_forall_lt` splits the elements of a finite set after `s` into its
  first such element and the elements after a later point.
* `Finset.convex_filter_erase_le` shows that the elements of a finite set up to a given point, once
  a lower bound `m` of the set is removed, contain every element of the set between two of them.
* `Finset.sum_powerset_neg_one_pow_card_of_ring` evaluates the alternating sum over the subsets of
  a finset in an arbitrary ring.
* `Finset.sum_powerset_neg_one_pow_mul_eq_zero` pairs subsets that differ by one element
  to cancel a signed sum.
* `Finset.sum_Icc_neg_one_pow_card_sub_card_left` and
  `Finset.sum_Icc_neg_one_pow_card_sub_card_right` compute the Möbius function of the Boolean
  lattice of finsets: the signed sum over an interval `[s, t]` is `1` if `s = t` and `0`
  otherwise.
* `Finset.sum_powerset_sum_powerset_eq_sum_powerset_sum_Icc` interchanges a double sum over
  `S ∈ U.powerset` and `T ∈ S.powerset` into a sum over `T ∈ U.powerset` and `S ∈ Icc T U`.
* `Finset.neg_one_pow_card_filter_lt_mul_insert`, `Finset.neg_one_pow_card_filter_lt_mul_erase`
  and `Finset.neg_one_pow_card_filter_lt_mul_insert_insert` show that inserting a new element and
  deleting an existing element of an ordered finset in either order, deleting two distinct
  elements in either order, or inserting two distinct new elements in either order, gives
  opposite Koszul signs.
* `Finset.card_filter_lt_add_card_filter_gt_add_one` splits a finset of a linear order at one of its
  elements, and `Finset.filter_lt_subset_Ioo` and `Finset.filter_gt_subset_Ioo` place the two
  halves of a finset inside an open interval between the split point and an endpoint;
  `Finset.add_one_add_card_erase_eq_zero` and `Finset.neg_card_filter_lt_add_neg_card_filter_gt`
  are the corresponding identities for an integer cancelling the cardinality of the finset.
* `Finset.card_filter_apply_lt_lt_card_filter_apply_lt`, `Finset.card_filter_apply_lt_lt_card`,
  `Finset.injOn_card_filter_apply_lt` and `Finset.exists_card_filter_apply_lt_eq` describe the
  positions `#{c ∈ s | f a < f c}` of the elements of a finset `s` in the decreasing order of a key
  `f : ι → α` with values in an order: they decrease as the key grows, lie below `#s`, and, for a
  key injective on `s`, enumerate the numbers below `#s` without repetition.
* `Finset.Nonempty.exists_forall_lt_insert_eq` writes a nonempty finset of a linear order as its
  minimum inserted into a finset above it, and `Finset.min'_insert_of_forall_le` recovers that
  minimum.
* `Finset.filter_lt_eq_erase_of_forall_le` identifies the elements above a lower bound with the
  erasure of the lower bound.
* `Finset.exists_adjacent_eq_of_not_card_image_and_image_subset_Ioo` finds two consecutive points
  identified by a monotone map that is not injective on a finset `T` inside `Ioo a b`, or does not
  map it strictly between the images of `a` and `b`, and
  `Finset.card_image_comp_eq_and_image_comp_subset_Ioo_iff` splits that condition for a composite
  of maps. `StrictMono.image_subset_Ioo` maps a finset inside `Ioo a b` into the interval between
  the images of `a` and `b` under a strictly monotone map, and
  `StrictMono.exists_image_eq_of_subset_Ioo` lifts such an interval and finset along it.
* `Finset.card_symmDiff_add_two_mul_card_inter` and `Finset.even_card_symmDiff_iff` compare the
  cardinality of a symmetric difference with the cardinalities of its two arguments: exactly, and
  modulo two.
* `Finset.eq_or_eq_of_mem_pair`: every element of the pair `{a, b}`, as a subtype, is `a` or
  `b`.
* `Finset.map_swap_pair`, `Finset.map_swap_pair_right` and `Finset.map_swap_eq_self_iff`
  describe how a transposition moves a finset around, and
  `Finset.mem_map_swap_symmDiff_pair_iff`, `Finset.involutive_map_swap_symmDiff_pair` and
  `Finset.map_swap_symmDiff_pair_eq_self_iff` do the same for a transposition composed with the
  toggle of the two transposed points.
* `Finset.mem_map_swap_prodCongr_refl_iff_of_ne` and
  `Finset.mk_mem_map_swap_prodCongr_refl_iff` describe membership in a finset of pairs whose
  first coordinates are transposed.
* `Finset.union_eq_union_and_disjoint_and_disjoint_of_repartition` shows that two pairs of
  disjoint finsets partition the same elements, given two such partitions with which they agree
  away from a set of exceptional elements, and a comparison at the exceptional elements.
* `Finset.sum_filter_le_sum_filter_le` reindexes a double sum over chains in a finite type with a
  `≤` relation.
* `Finset.sum_sum_add_swap_mul` splits `∑ i ∈ s, (∑ j ∈ s, (a i j + a j i)) * f i` into the
  double sums of `a i j * f i` and `a i j * f j`.
* `Finset.filter_ne_product_of_disjoint` says that every pair in the product of disjoint finsets
  has distinct coordinates, `Finset.filter_ne_product_nonempty` finds such a pair when the first
  factor has two elements and the second is nonempty, `Finset.card_filter_ne_product` counts the
  pairs with distinct coordinates in any product by their first coordinate,
  `Finset.card_filter_ne_product_comm`
  says that this count is symmetric in the two factors,
  `Finset.card_mul_card_le_two_mul_card_filter_ne_product` says that these pairs make up at least
  half of the product when the second factor has at least two elements, and
  `Finset.card_filter_ne_product_mul_card_le` bounds the proportion of these pairs in a
  subproduct of the product of two equal or disjoint finsets. Likewise
  `Finset.sq_mul_card_filter_ne_product_le` says that a rectangle with `ε`-fraction sides carries
  an `ε²`-fraction of the distinct pairs of a disjoint block, and `Finset.card_offDiag_le_sq`
  states `#s.offDiag ≤ #s ^ 2`.
* `Finset.mapsTo_sub_offDiag_erase_zero`: differences of off-diagonal pairs are nonzero.
* `TauCeti.sum_piecewise_eq_sum_update_of_card_eq_succ` reindexes a sum of `Finset.piecewise` terms
  over the subsets of size one less than `card ι` as a sum of `Function.update` terms over `ι`. It
  is what turns a formula indexed by "all but one point" into one indexed by the omitted point, as
  in the change-origin and derivative computations for multilinear series.
* `Finset.injOn_insert_erase` keeps a map injective on a finset when one point is replaced by
  another point with the same image, and `Finset.injOn_insert_erase_iff` shows that such a
  replacement by a point outside the finset does not change injectivity.
* `Finset.sdiff_coe_filter_mem_eq`: removing from a set `U` the points of a finset `S` lying in
  `U` is removing all of `S`.
* `Finset.filter_le_eq_insert_filter_lt`, `Finset.filter_lt_eq_empty_or_exists_filter_le`, and
  `Finset.forall_filter_lt_of_forall_filter_le`: for a ranking `o : ι → α` into a linear order on a
  finite type, `{l | o l ≤ o k}` splits as `insert k {l | o l < o k}` (when `o` is injective),
  every strict initial segment `{l | o l < o k}` is empty or a closed initial segment
  `{l | o l ≤ o m}`, and any property holding on `∅` and on all closed initial segments holds on
  all strict initial segments.
* `Finset.disjoint_of_val_add_val_subset`: if `s.val + t.val ⊆ u.val + v.val` and `u` and `v` are
  disjoint from `X`, then `s` and `t` are disjoint from `X`.
-/

public section

namespace TauCeti

end TauCeti

namespace Finset

open scoped symmDiff

/-- **Deleting two distinct elements of an ordered finset in either order gives opposite Koszul
signs.** -/
theorem neg_one_pow_card_filter_lt_mul_erase {α R : Type*} [LinearOrder α] [Monoid R]
    [HasDistribNeg R]
    {s : Finset α} {i j : α} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    (-1 : R) ^ ({k ∈ s | k < i}).card * (-1) ^ ({k ∈ s.erase i | k < j}).card =
      -((-1) ^ ({k ∈ s | k < j}).card * (-1) ^ ({k ∈ s.erase j | k < i}).card) := by
  rcases hij.lt_or_gt with hij | hji
  · have hi' : i ∈ {k ∈ s | k < j} := mem_filter.2 ⟨hi, hij⟩
    have hj' : j ∉ {k ∈ s | k < i} := by simp [hij.not_gt]
    simp only [filter_erase, erase_eq_of_notMem hj', ← card_erase_add_one hi', pow_succ]
    simp [← pow_add, add_comm]
  · have hi' : i ∉ {k ∈ s | k < j} := by simp [hji.not_gt]
    have hj' : j ∈ {k ∈ s | k < i} := mem_filter.2 ⟨hj, hji⟩
    simp only [filter_erase, erase_eq_of_notMem hi', ← card_erase_add_one hj', pow_succ]
    simp [← pow_add, add_comm]

section Key

variable {ι α : Type*} {s : Finset ι} {f : ι → α}

end Key

end Finset

namespace TauCeti

end TauCeti

namespace Finset

end Finset
