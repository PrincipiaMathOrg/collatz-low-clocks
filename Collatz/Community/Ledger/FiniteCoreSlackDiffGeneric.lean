import Mathlib

/- Finite-core slack difference budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackMaxGeneric lands).
   Consumer: Ellison finite core / slack finite checks:
   differences of finite block families. Abstract rational
   algebra only; no external constant, absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackDiffGeneric

open Finset

variable {ι : Type*} {s : Finset ι} {a b x : ι → ℚ}

/-- Total of pointwise differences is the difference of totals. -/
theorem sum_sub_eq :
    ∑ i ∈ s, (a i - b i) = (∑ i ∈ s, a i) - ∑ i ∈ s, b i :=
  Finset.sum_sub_distrib a b

/-- Pointwise domination makes the difference total nonnegative. -/
theorem sum_sub_nonneg (h : ∀ i ∈ s, b i ≤ a i) :
    0 ≤ ∑ i ∈ s, (a i - b i) :=
  Finset.sum_nonneg fun i hi => sub_nonneg.mpr (h i hi)

/-- A budget on the difference total bounds the left total by
    the right total plus the budget. -/
theorem sum_le_of_sum_sub_le {c : ℚ}
    (h : ∑ i ∈ s, (a i - b i) ≤ c) :
    ∑ i ∈ s, a i ≤ (∑ i ∈ s, b i) + c := by
  rw [sum_sub_eq] at h
  linarith

/-- Pointwise slack caps bound the difference total by the
    slack total. -/
theorem sum_sub_le_budget (h : ∀ i ∈ s, a i - b i ≤ x i) :
    ∑ i ∈ s, (a i - b i) ≤ ∑ i ∈ s, x i :=
  Finset.sum_le_sum h

/-- Absolute difference total is at most the total of absolute
    pointwise differences. -/
theorem abs_sum_sub_le :
    |(∑ i ∈ s, a i) - ∑ i ∈ s, b i|
      ≤ ∑ i ∈ s, |a i - b i| := by
  rw [← sum_sub_eq]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Equal pointwise blocks have zero difference total. -/
theorem sum_sub_self_eq (h : ∀ i ∈ s, a i = b i) :
    ∑ i ∈ s, (a i - b i) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [h i hi, sub_self]

/-- Difference total is antisymmetric in the two families. -/
theorem sum_sub_antisymm :
    ∑ i ∈ s, (a i - b i) = -∑ i ∈ s, (b i - a i) := by
  rw [sum_sub_eq, sum_sub_eq]
  ring

/-- Adding a common pointwise shift to both families leaves
    the difference total unchanged. -/
theorem sum_sub_add_common_eq :
    ∑ i ∈ s, ((a i + x i) - (b i + x i))
      = ∑ i ∈ s, (a i - b i) := by
  apply Finset.sum_congr rfl
  intro i _
  ring

end Collatz.Community.Ledger.FiniteCoreSlackDiffGeneric
