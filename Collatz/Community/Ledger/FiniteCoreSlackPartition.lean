import Mathlib

/- Finite-core slack partition budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackGeneric lands).
   Consumer: Ellison finite core / slack finite checks:
   disjoint unions, subsets, and insertions of finite
   block families. Abstract rational algebra only; no
   external constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackPartition

open Finset

variable {ι : Type*} [DecidableEq ι] {s t : Finset ι} {a b : ι → ℚ}

/-- Disjoint union totals split. -/
theorem sum_union_split (h : Disjoint s t) :
    ∑ i ∈ s ∪ t, a i = (∑ i ∈ s, a i) + ∑ i ∈ t, a i :=
  Finset.sum_union h

/-- Pointwise budgets combine over a disjoint union. -/
theorem sum_union_le (h : Disjoint s t)
    (hs : ∀ i ∈ s, a i ≤ b i) (ht : ∀ i ∈ t, a i ≤ b i) :
    ∑ i ∈ s ∪ t, a i ≤ ∑ i ∈ s ∪ t, b i := by
  rw [Finset.sum_union h, Finset.sum_union h]
  exact add_le_add (Finset.sum_le_sum hs) (Finset.sum_le_sum ht)

/-- Nonnegative subfamily total is bounded by the whole. -/
theorem subset_sum_le (hst : s ⊆ t)
    (h0 : ∀ i ∈ t, i ∉ s → 0 ≤ a i) :
    ∑ i ∈ s, a i ≤ ∑ i ∈ t, a i :=
  Finset.sum_le_sum_of_subset_of_nonneg hst h0

/-- A budget for the whole bounds any nonnegative subfamily. -/
theorem subset_budget (hst : s ⊆ t) (x : ℚ)
    (h0 : ∀ i ∈ t, i ∉ s → 0 ≤ a i)
    (hsum : ∑ i ∈ t, a i ≤ x) :
    ∑ i ∈ s, a i ≤ x :=
  le_trans (Finset.sum_le_sum_of_subset_of_nonneg hst h0) hsum

/-- Inserting a fresh block adds its total. -/
theorem sum_insert_split {i : ι} (hi : i ∉ s) :
    ∑ j ∈ insert i s, a j = a i + ∑ j ∈ s, a j :=
  Finset.sum_insert hi

/-- Insert budget iff the fresh block fits the remainder. -/
theorem insert_le_iff {i : ι} (hi : i ∉ s) (x : ℚ) :
    ∑ j ∈ insert i s, a j ≤ x ↔ a i ≤ x - ∑ j ∈ s, a j := by
  rw [Finset.sum_insert hi]
  constructor <;> intro hh <;> linarith

/-- Singleton total. -/
theorem sum_singleton_total (i : ι) :
    ∑ j ∈ {i}, a j = a i :=
  Finset.sum_singleton a i

/-- Complement within a larger family splits the total. -/
theorem sum_sdiff_split (hst : s ⊆ t) :
    (∑ i ∈ t \ s, a i) + ∑ i ∈ s, a i = ∑ i ∈ t, a i :=
  Finset.sum_sdiff hst

end Collatz.Community.Ledger.FiniteCoreSlackPartition
