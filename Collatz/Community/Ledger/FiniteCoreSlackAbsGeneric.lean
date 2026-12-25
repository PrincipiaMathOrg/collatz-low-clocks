import Mathlib

/- Finite-core slack absolute budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackSubsetGeneric
   lands). Consumer: Ellison finite core / slack finite
   checks: absolute finite block budgets. Abstract
   rational algebra only; no external constant,
   absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackAbsGeneric

open Finset

variable {ι : Type*} {s : Finset ι} {a b : ι → ℚ}

/-- Absolute total is at most the total of absolute blocks. -/
theorem abs_sum_le_sum_abs :
    |∑ i ∈ s, a i| ≤ ∑ i ∈ s, |a i| :=
  Finset.abs_sum_le_sum_abs a s

/-- Absolute-block total inherits a pointwise cap budget. -/
theorem sum_abs_le_budget {x : ι → ℚ}
    (h : ∀ i ∈ s, |a i| ≤ x i) :
    ∑ i ∈ s, |a i| ≤ ∑ i ∈ s, x i :=
  Finset.sum_le_sum h

/-- Absolute total is at most count times a uniform cap. -/
theorem abs_sum_le_card_mul {c : ℚ}
    (h : ∀ i ∈ s, |a i| ≤ c) :
    |∑ i ∈ s, a i| ≤ s.card * c := by
  calc |∑ i ∈ s, a i| ≤ ∑ i ∈ s, |a i| :=
        Finset.abs_sum_le_sum_abs a s
    _ ≤ ∑ _i ∈ s, c := Finset.sum_le_sum h
    _ = s.card * c := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Absolute-block total is nonnegative. -/
theorem sum_abs_nonneg : 0 ≤ ∑ i ∈ s, |a i| :=
  Finset.sum_nonneg fun i _ => abs_nonneg (a i)

/-- Negating blocks negates the total. -/
theorem sum_neg_eq : ∑ i ∈ s, (-a i) = -∑ i ∈ s, a i := by
  rw [Finset.sum_neg_distrib]

/-- Absolute difference total bounds the total difference. -/
theorem abs_sum_sub_le :
    |∑ i ∈ s, (a i - b i)| ≤ ∑ i ∈ s, |a i - b i| :=
  Finset.abs_sum_le_sum_abs _ _

/-- A single block absolute value is at most the
    absolute-block total. -/
theorem abs_single_le_sum_abs {i : ι} (hi : i ∈ s) :
    |a i| ≤ ∑ j ∈ s, |a j| :=
  Finset.single_le_sum (fun j _ => abs_nonneg (a j)) hi

/-- Constant absolute blocks total count times absolute
    constant. -/
theorem sum_abs_const (c : ℚ) :
    ∑ _i ∈ s, |c| = s.card * |c| := by
  rw [Finset.sum_const, nsmul_eq_mul]

end Collatz.Community.Ledger.FiniteCoreSlackAbsGeneric
