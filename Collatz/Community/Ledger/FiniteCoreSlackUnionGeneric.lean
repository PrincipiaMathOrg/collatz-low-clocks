import Mathlib

/- Finite-core slack union budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackRangeGeneric lands).
   Consumer: Ellison finite core / slack finite checks:
   merged finite block families. Abstract rational algebra
   only; no external constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackUnionGeneric

open Finset

variable {ι : Type*} [DecidableEq ι] {s t : Finset ι} {a : ι → ℚ}

/-- A nonnegative left family total is at most the union total. -/
theorem sum_left_le_sum_union
    (h : ∀ i ∈ s ∪ t, i ∉ s → 0 ≤ a i) :
    ∑ i ∈ s, a i ≤ ∑ i ∈ s ∪ t, a i :=
  Finset.sum_le_sum_of_subset_of_nonneg
    Finset.subset_union_left (fun i hi his => h i hi his)

/-- A nonnegative right family total is at most the union total. -/
theorem sum_right_le_sum_union
    (h : ∀ i ∈ s ∪ t, i ∉ t → 0 ≤ a i) :
    ∑ i ∈ t, a i ≤ ∑ i ∈ s ∪ t, a i :=
  Finset.sum_le_sum_of_subset_of_nonneg
    Finset.subset_union_right (fun i hi hit => h i hi hit)

/-- Union total inherits a budget from a containing family. -/
theorem sum_union_le_budget {u : Finset ι} {x : ℚ}
    (hsub : s ∪ t ⊆ u)
    (h : ∀ i ∈ u, i ∉ s ∪ t → 0 ≤ a i)
    (hx : ∑ i ∈ u, a i ≤ x) :
    ∑ i ∈ s ∪ t, a i ≤ x :=
  le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i hi his => h i hi his)) hx

/-- Nonnegative blocks have a nonnegative union total. -/
theorem sum_union_nonneg (h : ∀ i ∈ s ∪ t, 0 ≤ a i) :
    0 ≤ ∑ i ∈ s ∪ t, a i :=
  Finset.sum_nonneg h

/-- Positive blocks over a nonempty union have positive total. -/
theorem sum_union_pos (hs : (s ∪ t).Nonempty)
    (h : ∀ i ∈ s ∪ t, 0 < a i) :
    0 < ∑ i ∈ s ∪ t, a i :=
  Finset.sum_pos h hs

/-- Union block count is at most the sum of the counts. -/
theorem card_union_le : (s ∪ t).card ≤ s.card + t.card :=
  Finset.card_union_le s t

/-- Left block count is at most the union count. -/
theorem card_left_le_card_union : s.card ≤ (s ∪ t).card :=
  Finset.card_le_card Finset.subset_union_left

/-- Constant blocks over a union total count times constant. -/
theorem sum_union_const (c : ℚ) :
    ∑ _i ∈ s ∪ t, c = (s ∪ t).card * c := by
  rw [Finset.sum_const, nsmul_eq_mul]

end Collatz.Community.Ledger.FiniteCoreSlackUnionGeneric
