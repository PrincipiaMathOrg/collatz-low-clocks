import Mathlib

/- Finite-core slack singleton budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackInterGeneric lands).
   Consumer: Ellison finite core / slack finite checks:
   one-block and empty finite families. Abstract rational
   algebra only; no external constant, absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackSingletonGeneric

open Finset

variable {ι : Type*} [DecidableEq ι] {a : ι → ℚ}

/-- A singleton total is the single block. -/
theorem sum_singleton_eq (i : ι) :
    ∑ j ∈ ({i} : Finset ι), a j = a i :=
  Finset.sum_singleton a i

/-- The empty total is zero. -/
theorem sum_empty_eq :
    ∑ j ∈ (∅ : Finset ι), a j = 0 :=
  Finset.sum_empty

/-- A nonnegative singleton block has nonnegative total. -/
theorem sum_singleton_nonneg {i : ι} (h : 0 ≤ a i) :
    0 ≤ ∑ j ∈ ({i} : Finset ι), a j := by
  rw [sum_singleton_eq]; exact h

/-- A singleton total under a block budget stays in budget. -/
theorem sum_singleton_le_budget {i : ι} {x : ℚ}
    (h : a i ≤ x) :
    ∑ j ∈ ({i} : Finset ι), a j ≤ x := by
  rw [sum_singleton_eq]; exact h

/-- A singleton has one block. -/
theorem card_singleton_eq (i : ι) :
    ({i} : Finset ι).card = 1 :=
  Finset.card_singleton i

/-- The empty family has no blocks. -/
theorem card_empty_eq : (∅ : Finset ι).card = 0 :=
  Finset.card_empty

/-- Absolute singleton total is the absolute block. -/
theorem abs_sum_singleton (i : ι) :
    |∑ j ∈ ({i} : Finset ι), a j| = |a i| := by
  rw [sum_singleton_eq]

/-- Constant singleton total is the constant. -/
theorem sum_singleton_const (i : ι) (c : ℚ) :
    ∑ _j ∈ ({i} : Finset ι), c = c := by
  simp

end Collatz.Community.Ledger.FiniteCoreSlackSingletonGeneric
