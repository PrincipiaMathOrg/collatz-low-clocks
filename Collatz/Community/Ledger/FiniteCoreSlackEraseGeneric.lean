import Mathlib

/- Finite-core slack erase-one-block budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackInsertGeneric lands).
   Consumer: Ellison finite core / slack finite checks.
   Abstract rational algebra only; no external
   constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackEraseGeneric

open Finset

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι → ℚ}

/-- Erasing a present block removes exactly its contribution. -/
theorem sum_erase_add_eq {i : ι} (hi : i ∈ s) :
    a i + ∑ j ∈ s.erase i, a j = ∑ j ∈ s, a j :=
  Finset.add_sum_erase s a hi

/-- Erased total equals whole total minus the block. -/
theorem sum_erase_eq {i : ι} (hi : i ∈ s) :
    ∑ j ∈ s.erase i, a j = (∑ j ∈ s, a j) - a i := by
  have h := sum_erase_add_eq (s := s) (a := a) hi
  linarith

/-- Erasing an absent block changes nothing. -/
theorem sum_erase_notMem_eq {i : ι} (hi : i ∉ s) :
    ∑ j ∈ s.erase i, a j = ∑ j ∈ s, a j := by
  rw [Finset.erase_eq_of_notMem hi]

/-- Erasing a nonnegative block cannot raise the total. -/
theorem sum_erase_le {i : ι} (hi : i ∈ s) (h : 0 ≤ a i) :
    ∑ j ∈ s.erase i, a j ≤ ∑ j ∈ s, a j := by
  rw [sum_erase_eq hi]; linarith

/-- Erased total inherits a whole-total budget when the
    erased block is nonnegative. -/
theorem sum_erase_le_budget {i : ι} {x : ℚ} (hi : i ∈ s)
    (h : 0 ≤ a i) (hx : ∑ j ∈ s, a j ≤ x) :
    ∑ j ∈ s.erase i, a j ≤ x :=
  le_trans (sum_erase_le hi h) hx

/-- Erasing a present block lowers the count by one. -/
theorem card_erase_eq {i : ι} (hi : i ∈ s) :
    (s.erase i).card = s.card - 1 :=
  Finset.card_erase_of_mem hi

/-- Erased total of nonnegative blocks is nonnegative. -/
theorem sum_erase_nonneg {i : ι}
    (h : ∀ j ∈ s.erase i, 0 ≤ a j) :
    0 ≤ ∑ j ∈ s.erase i, a j :=
  Finset.sum_nonneg h

/-- A single present block is at most the total when the
    remaining blocks are nonnegative. -/
theorem single_le_sum {i : ι} (hi : i ∈ s)
    (h : ∀ j ∈ s.erase i, 0 ≤ a j) :
    a i ≤ ∑ j ∈ s, a j := by
  have h1 := sum_erase_add_eq (s := s) (a := a) hi
  have h2 : 0 ≤ ∑ j ∈ s.erase i, a j := Finset.sum_nonneg h
  linarith

end Collatz.Community.Ledger.FiniteCoreSlackEraseGeneric
