import Mathlib

/- Finite-core slack negative-part budgets (lean-f prep,
   do-not-submit until predecessor in generic chain
   lands). Consumer: Ellison finite core / slack finite
   checks. Abstract rational algebra only; no external
   constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackNegGeneric

open Finset

variable {ι : Type*} {s : Finset ι} {a b x : ι → ℚ}

/-- A negated block is at most its negative part. -/
theorem neg_le_neg_part {i : ι} : -a i ≤ max (-a i) 0 :=
  le_max_left _ _

/-- Negative parts are nonnegative. -/
theorem zero_le_neg_part {i : ι} : 0 ≤ max (-a i) 0 :=
  le_max_right _ _

/-- The negated total is at most the negative-part total. -/
theorem sum_neg_le_sum_neg_part :
    ∑ i ∈ s, (-a i) ≤ ∑ i ∈ s, max (-a i) 0 :=
  Finset.sum_le_sum fun i _ => le_max_left _ _

/-- The negative-part total is nonnegative. -/
theorem sum_neg_part_nonneg :
    0 ≤ ∑ i ∈ s, max (-a i) 0 :=
  Finset.sum_nonneg fun i _ => le_max_right _ _

/-- A negative part is at most the absolute value. -/
theorem neg_part_le_abs {i : ι} : max (-a i) 0 ≤ |a i| :=
  max_le (neg_le_abs _) (abs_nonneg _)

/-- The negative-part total is at most the absolute total. -/
theorem sum_neg_part_le_sum_abs :
    ∑ i ∈ s, max (-a i) 0 ≤ ∑ i ∈ s, |a i| :=
  Finset.sum_le_sum fun i _ =>
    max_le (neg_le_abs _) (abs_nonneg _)

/-- Nonpositive blocks have negative part the negation. -/
theorem neg_part_of_nonpos {i : ι} (h : a i ≤ 0) :
    max (-a i) 0 = -a i :=
  max_eq_left (by linarith)

/-- Nonnegative blocks have zero negative part. -/
theorem neg_part_of_nonneg {i : ι} (h : 0 ≤ a i) :
    max (-a i) 0 = 0 :=
  max_eq_right (by linarith)


end Collatz.Community.Ledger.FiniteCoreSlackNegGeneric
