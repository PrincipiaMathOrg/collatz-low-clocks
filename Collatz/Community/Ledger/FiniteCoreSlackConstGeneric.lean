import Mathlib

/- Finite-core slack constant budgets (lean-f prep,
   do-not-submit until predecessor in generic chain
   lands). Consumer: Ellison finite core / slack finite
   checks. Abstract rational algebra only; no external
   constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackConstGeneric

open Finset

variable {ι : Type*} {s : Finset ι} {a b x : ι → ℚ}

/-- Constant blocks total count times the constant. -/
theorem sum_const_eq (c : ℚ) :
    ∑ _i ∈ s, c = s.card * c := by
  rw [Finset.sum_const, nsmul_eq_mul]

/-- Adding a constant to every block adds count times it. -/
theorem sum_const_add_eq (c : ℚ) :
    ∑ i ∈ s, (c + a i) = s.card * c + ∑ i ∈ s, a i := by
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

/-- Adding a constant on the right adds count times it. -/
theorem sum_add_const_eq (c : ℚ) :
    ∑ i ∈ s, (a i + c) = (∑ i ∈ s, a i) + s.card * c := by
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

/-- Subtracting blocks from a constant totals accordingly. -/
theorem sum_const_sub_eq (c : ℚ) :
    ∑ i ∈ s, (c - a i) = s.card * c - ∑ i ∈ s, a i := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

/-- Subtracting a constant from every block subtracts count times it. -/
theorem sum_sub_const_eq (c : ℚ) :
    ∑ i ∈ s, (a i - c) = (∑ i ∈ s, a i) - s.card * c := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

/-- Negated constants total the negated count multiple. -/
theorem sum_const_neg_eq (c : ℚ) :
    ∑ _i ∈ s, (-c) = -(s.card * c) := by
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Two constants added pointwise total count times their sum. -/
theorem sum_const_add_const_eq (c d : ℚ) :
    ∑ _i ∈ s, (c + d) = s.card * (c + d) := by
  rw [Finset.sum_const, nsmul_eq_mul]

/-- A constant difference totals count times the difference. -/
theorem sum_const_sub_const_eq (c d : ℚ) :
    ∑ _i ∈ s, (c - d) = s.card * (c - d) := by
  rw [Finset.sum_const, nsmul_eq_mul]

end Collatz.Community.Ledger.FiniteCoreSlackConstGeneric
