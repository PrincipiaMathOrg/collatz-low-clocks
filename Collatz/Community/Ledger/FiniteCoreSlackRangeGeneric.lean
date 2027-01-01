import Mathlib

/- Finite-core slack range-window budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackImageGeneric lands).
   Consumer: Ellison finite core / slack finite checks:
   consecutive finite windows. Abstract rational algebra
   only; no external constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackRangeGeneric

open Finset

variable {a : ℕ → ℚ}

/-- Extending a window by one step adds that step. -/
theorem sum_range_succ_eq (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), a i
      = (∑ i ∈ Finset.range n, a i) + a n :=
  Finset.sum_range_succ a n

/-- Empty window totals zero. -/
theorem sum_range_zero_eq :
    ∑ i ∈ Finset.range 0, a i = 0 := by simp

/-- One-step window is that step. -/
theorem sum_range_one_eq :
    ∑ i ∈ Finset.range 1, a i = a 0 := by simp

/-- Window of nonnegative steps is nonnegative. -/
theorem sum_range_nonneg {n : ℕ}
    (h : ∀ i ∈ Finset.range n, 0 ≤ a i) :
    0 ≤ ∑ i ∈ Finset.range n, a i :=
  Finset.sum_nonneg h

/-- Per-step caps bound a window by length times cap. -/
theorem sum_range_le_card_mul {n : ℕ} {c : ℚ}
    (h : ∀ i ∈ Finset.range n, a i ≤ c) :
    ∑ i ∈ Finset.range n, a i ≤ n * c := by
  calc ∑ i ∈ Finset.range n, a i
      ≤ ∑ _i ∈ Finset.range n, c := Finset.sum_le_sum h
    _ = n * c := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Window total is monotone in length for nonnegative steps. -/
theorem sum_range_mono {m n : ℕ} (hmn : m ≤ n)
    (h : ∀ i ∈ Finset.range n, 0 ≤ a i) :
    ∑ i ∈ Finset.range m, a i ≤ ∑ i ∈ Finset.range n, a i := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_subset.mpr (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le hx hmn))
  · intro i hi _
    exact h i hi

/-- Absolute window total is at most sum of absolutes. -/
theorem abs_sum_range_le (n : ℕ) :
    |∑ i ∈ Finset.range n, a i|
      ≤ ∑ i ∈ Finset.range n, |a i| :=
  Finset.abs_sum_le_sum_abs a (Finset.range n)

/-- Constant steps over a window total length times constant. -/
theorem sum_range_const (n : ℕ) (c : ℚ) :
    ∑ _i ∈ Finset.range n, c = n * c := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Collatz.Community.Ledger.FiniteCoreSlackRangeGeneric
