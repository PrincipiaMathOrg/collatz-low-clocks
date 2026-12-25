import Mathlib

/- Finite-core slack two-block budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackEraseGeneric lands).
   Consumer: Ellison finite core / slack finite checks.
   Abstract rational algebra only; no external
   constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackPairGeneric

open Finset

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι → ℚ}

/-- Two distinct blocks total their two contributions. -/
theorem sum_pair_eq {i j : ι} (h : i ≠ j) :
    ∑ k ∈ ({i, j} : Finset ι), a k = a i + a j :=
  Finset.sum_pair h

/-- A repeated block collapses to a singleton total. -/
theorem sum_pair_self_eq (i : ι) :
    ∑ k ∈ ({i, i} : Finset ι), a k = a i := by
  simp

/-- Two nonnegative blocks have nonnegative total. -/
theorem sum_pair_nonneg {i j : ι} (h : i ≠ j)
    (hi : 0 ≤ a i) (hj : 0 ≤ a j) :
    0 ≤ ∑ k ∈ ({i, j} : Finset ι), a k := by
  rw [sum_pair_eq h]; linarith

/-- Two-block budget from separate block budgets. -/
theorem sum_pair_le_budget {i j : ι} {x y : ℚ} (h : i ≠ j)
    (hi : a i ≤ x) (hj : a j ≤ y) :
    ∑ k ∈ ({i, j} : Finset ι), a k ≤ x + y := by
  rw [sum_pair_eq h]; linarith

/-- Each of two blocks is at most the pair total when the
    other is nonnegative. -/
theorem fst_le_sum_pair {i j : ι} (h : i ≠ j) (hj : 0 ≤ a j) :
    a i ≤ ∑ k ∈ ({i, j} : Finset ι), a k := by
  rw [sum_pair_eq h]; linarith

/-- Symmetric form for the second block. -/
theorem snd_le_sum_pair {i j : ι} (h : i ≠ j) (hi : 0 ≤ a i) :
    a j ≤ ∑ k ∈ ({i, j} : Finset ι), a k := by
  rw [sum_pair_eq h]; linarith

/-- Absolute pair total is at most the sum of absolutes. -/
theorem abs_sum_pair_le {i j : ι} (h : i ≠ j) :
    |∑ k ∈ ({i, j} : Finset ι), a k| ≤ |a i| + |a j| := by
  rw [sum_pair_eq h]; exact abs_add_le _ _

/-- Constant blocks over a two-block family. -/
theorem sum_pair_const {i j : ι} (h : i ≠ j) (c : ℚ) :
    ∑ _k ∈ ({i, j} : Finset ι), c = 2 * c := by
  rw [Finset.sum_const, Finset.card_pair h, nsmul_eq_mul]
  norm_num

end Collatz.Community.Ledger.FiniteCoreSlackPairGeneric
