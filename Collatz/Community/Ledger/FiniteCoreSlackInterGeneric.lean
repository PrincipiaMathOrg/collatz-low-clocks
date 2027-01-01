import Mathlib

/- Finite-core slack intersection budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackUnionGeneric lands).
   Consumer: Ellison finite core / slack finite checks:
   shared finite block families. Abstract rational algebra
   only; no external constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackInterGeneric

open Finset

variable {ι : Type*} [DecidableEq ι] {s t : Finset ι} {a : ι → ℚ}

/-- Intersection total is at most the left total when the
    left-only blocks are nonnegative. -/
theorem sum_inter_le_left
    (h : ∀ i ∈ s, i ∉ s ∩ t → 0 ≤ a i) :
    ∑ i ∈ s ∩ t, a i ≤ ∑ i ∈ s, a i :=
  Finset.sum_le_sum_of_subset_of_nonneg
    Finset.inter_subset_left (fun i hi his => h i hi his)

/-- Intersection total is at most the right total when the
    right-only blocks are nonnegative. -/
theorem sum_inter_le_right
    (h : ∀ i ∈ t, i ∉ s ∩ t → 0 ≤ a i) :
    ∑ i ∈ s ∩ t, a i ≤ ∑ i ∈ t, a i :=
  Finset.sum_le_sum_of_subset_of_nonneg
    Finset.inter_subset_right (fun i hi his => h i hi his)

/-- Intersection total inherits a left-total budget. -/
theorem sum_inter_le_budget {x : ℚ}
    (h : ∀ i ∈ s, i ∉ s ∩ t → 0 ≤ a i)
    (hx : ∑ i ∈ s, a i ≤ x) :
    ∑ i ∈ s ∩ t, a i ≤ x :=
  le_trans (sum_inter_le_left h) hx

/-- Nonnegative blocks have a nonnegative intersection total. -/
theorem sum_inter_nonneg (h : ∀ i ∈ s ∩ t, 0 ≤ a i) :
    0 ≤ ∑ i ∈ s ∩ t, a i :=
  Finset.sum_nonneg h

/-- Positive blocks over a nonempty intersection are positive. -/
theorem sum_inter_pos (hs : (s ∩ t).Nonempty)
    (h : ∀ i ∈ s ∩ t, 0 < a i) :
    0 < ∑ i ∈ s ∩ t, a i :=
  Finset.sum_pos h hs

/-- Intersection block count is at most the left count. -/
theorem card_inter_le_left : (s ∩ t).card ≤ s.card :=
  Finset.card_le_card Finset.inter_subset_left

/-- Intersection block count is at most the right count. -/
theorem card_inter_le_right : (s ∩ t).card ≤ t.card :=
  Finset.card_le_card Finset.inter_subset_right

/-- Constant blocks over an intersection total count times
    the constant. -/
theorem sum_inter_const (c : ℚ) :
    ∑ _i ∈ s ∩ t, c = (s ∩ t).card * c := by
  rw [Finset.sum_const, nsmul_eq_mul]

end Collatz.Community.Ledger.FiniteCoreSlackInterGeneric
