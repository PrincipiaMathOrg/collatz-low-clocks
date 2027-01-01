import Mathlib

/- Finite-core slack positive-part budgets (lean-f prep,
   do-not-submit until predecessor in generic chain
   lands). Consumer: Ellison finite core / slack finite
   checks. Abstract rational algebra only; no external
   constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackPosGeneric

open Finset

variable {ι : Type*} {s : Finset ι} {a b x : ι → ℚ}

/-- A block is at most its positive part. -/
theorem le_pos_part {i : ι} : a i ≤ max (a i) 0 :=
  le_max_left _ _

/-- Positive parts are nonnegative. -/
theorem zero_le_pos_part {i : ι} : 0 ≤ max (a i) 0 :=
  le_max_right _ _

/-- The total is at most the positive-part total. -/
theorem sum_le_sum_pos_part :
    ∑ i ∈ s, a i ≤ ∑ i ∈ s, max (a i) 0 :=
  Finset.sum_le_sum fun i _ => le_max_left _ _

/-- The positive-part total is nonnegative. -/
theorem sum_pos_part_nonneg :
    0 ≤ ∑ i ∈ s, max (a i) 0 :=
  Finset.sum_nonneg fun i _ => le_max_right _ _

/-- A positive part is at most the absolute value. -/
theorem pos_part_le_abs {i : ι} : max (a i) 0 ≤ |a i| :=
  max_le (le_abs_self _) (abs_nonneg _)

/-- The positive-part total is at most the absolute total. -/
theorem sum_pos_part_le_sum_abs :
    ∑ i ∈ s, max (a i) 0 ≤ ∑ i ∈ s, |a i| :=
  Finset.sum_le_sum fun i _ =>
    max_le (le_abs_self _) (abs_nonneg _)

/-- Nonnegative blocks equal their positive parts. -/
theorem pos_part_of_nonneg {i : ι} (h : 0 ≤ a i) :
    max (a i) 0 = a i :=
  max_eq_left h

/-- Nonpositive blocks have zero positive part. -/
theorem pos_part_of_nonpos {i : ι} (h : a i ≤ 0) :
    max (a i) 0 = 0 :=
  max_eq_right h


end Collatz.Community.Ledger.FiniteCoreSlackPosGeneric
