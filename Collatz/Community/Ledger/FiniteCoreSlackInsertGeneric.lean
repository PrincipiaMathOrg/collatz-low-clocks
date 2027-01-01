import Mathlib

/- Finite-core slack insert-one-block budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackBoundGeneric lands).
   Consumer: Ellison finite core / slack finite checks.
   Abstract rational algebra only; no external
   constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackInsertGeneric

open Finset

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι → ℚ}

/-- Inserting a fresh block adds exactly its contribution. -/
theorem sum_insert_eq {i : ι} (hi : i ∉ s) :
    ∑ j ∈ insert i s, a j = a i + ∑ j ∈ s, a j :=
  Finset.sum_insert hi

/-- Inserting an existing block changes nothing. -/
theorem sum_insert_mem_eq {i : ι} (hi : i ∈ s) :
    ∑ j ∈ insert i s, a j = ∑ j ∈ s, a j := by
  rw [Finset.insert_eq_of_mem hi]

/-- A fresh nonnegative block cannot lower the total. -/
theorem sum_le_sum_insert {i : ι} (hi : i ∉ s) (h : 0 ≤ a i) :
    ∑ j ∈ s, a j ≤ ∑ j ∈ insert i s, a j := by
  rw [sum_insert_eq hi]; linarith

/-- Budget form: old total plus fresh block within budget. -/
theorem sum_insert_le_budget {i : ι} {x : ℚ} (hi : i ∉ s)
    (h : a i + ∑ j ∈ s, a j ≤ x) :
    ∑ j ∈ insert i s, a j ≤ x := by
  rw [sum_insert_eq hi]; exact h

/-- Inserting a fresh block raises the count by one. -/
theorem card_insert_eq {i : ι} (hi : i ∉ s) :
    (insert i s).card = s.card + 1 :=
  Finset.card_insert_of_notMem hi

/-- Inserted total of nonnegative blocks is nonnegative. -/
theorem sum_insert_nonneg {i : ι}
    (h : ∀ j ∈ insert i s, 0 ≤ a j) :
    0 ≤ ∑ j ∈ insert i s, a j :=
  Finset.sum_nonneg h

/-- Absolute inserted total is at most block plus old abs total. -/
theorem abs_sum_insert_le {i : ι} (hi : i ∉ s) :
    |∑ j ∈ insert i s, a j| ≤ |a i| + ∑ j ∈ s, |a j| := by
  rw [sum_insert_eq hi]
  have h1 := abs_add_le (a i) (∑ j ∈ s, a j)
  have h2 := Finset.abs_sum_le_sum_abs a s
  linarith

/-- Constant blocks over an inserted family. -/
theorem sum_insert_const {i : ι} (hi : i ∉ s) (c : ℚ) :
    ∑ _j ∈ insert i s, c = (s.card + 1) * c := by
  rw [Finset.sum_const, card_insert_eq hi, nsmul_eq_mul]
  push_cast
  ring

end Collatz.Community.Ledger.FiniteCoreSlackInsertGeneric
