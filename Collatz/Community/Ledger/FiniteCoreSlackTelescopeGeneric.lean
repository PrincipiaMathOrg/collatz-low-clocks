import Mathlib

/- Finite-core slack telescoping budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackWeightedGeneric lands).
   Consumer: Ellison finite core / slack finite checks:
   telescoping sums over finite windows. Abstract rational
   algebra only; no external constant, absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackTelescopeGeneric

open Finset

variable {a : ℕ → ℚ}

/-- Telescoping sum over a window is the endpoint difference. -/
theorem sum_range_sub_eq (n : ℕ) :
    ∑ i ∈ Finset.range n, (a (i + 1) - a i) = a n - a 0 :=
  Finset.sum_range_sub a n

/-- Reverse telescoping sum is the negated endpoint difference. -/
theorem sum_range_sub_rev_eq (n : ℕ) :
    ∑ i ∈ Finset.range n, (a i - a (i + 1)) = a 0 - a n :=
  Finset.sum_range_sub' a n

/-- Nondecreasing steps give a nonnegative telescoping total
    endpoint bound. -/
theorem le_of_steps_nonneg {n : ℕ}
    (h : ∀ i ∈ Finset.range n, 0 ≤ a (i + 1) - a i) :
    a 0 ≤ a n := by
  have hnn : 0 ≤ ∑ i ∈ Finset.range n, (a (i + 1) - a i) :=
    Finset.sum_nonneg h
  rw [sum_range_sub_eq] at hnn
  linarith

/-- Step caps bound the endpoint rise by the cap total. -/
theorem endpoint_le_of_step_caps {n : ℕ} {c : ℕ → ℚ}
    (h : ∀ i ∈ Finset.range n, a (i + 1) - a i ≤ c i) :
    a n ≤ a 0 + ∑ i ∈ Finset.range n, c i := by
  have hle : ∑ i ∈ Finset.range n, (a (i + 1) - a i)
      ≤ ∑ i ∈ Finset.range n, c i := Finset.sum_le_sum h
  rw [sum_range_sub_eq] at hle
  linarith

/-- Constant step cap bounds the endpoint rise by count times
    the cap. -/
theorem endpoint_le_const_cap {n : ℕ} {c : ℚ}
    (h : ∀ i ∈ Finset.range n, a (i + 1) - a i ≤ c) :
    a n ≤ a 0 + n * c := by
  have hle := endpoint_le_of_step_caps (a := a) (c := fun _ => c) h
  rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle

/-- Empty window has zero telescoping total. -/
theorem sum_range_zero_eq :
    ∑ i ∈ Finset.range 0, (a (i + 1) - a i) = 0 := by
  simp

/-- One-step window is the single difference. -/
theorem sum_range_one_eq :
    ∑ i ∈ Finset.range 1, (a (i + 1) - a i) = a 1 - a 0 := by
  simp

/-- Absolute endpoint difference is at most the total of
    absolute steps. -/
theorem abs_endpoint_le (n : ℕ) :
    |a n - a 0| ≤ ∑ i ∈ Finset.range n, |a (i + 1) - a i| := by
  rw [← sum_range_sub_eq]
  exact Finset.abs_sum_le_sum_abs _ _

end Collatz.Community.Ledger.FiniteCoreSlackTelescopeGeneric
