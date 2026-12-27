import Mathlib

/- Finite-core slack telescoping bounds (lean-f prep,
   Monotone landed f6d130a7).
   Consumer: Ellison finite core / slack finite checks.
   Successive slack increments telescope to endpoint
   differences, so finite-window drift is controlled by
   endpoints alone. Abstract rational algebra only; no
   external constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackTelescoping

open Finset

/-- Successive increments telescope over a window. -/
theorem sum_succ_sub (f : ℕ → ℚ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (f (k + 1) - f k))
      = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- Window drift plus the initial slack is the final
    slack. -/
theorem sum_succ_sub_add (f : ℕ → ℚ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (f (k + 1) - f k)) + f 0
      = f n := by
  rw [sum_succ_sub]
  ring

/-- Shifted successive increments telescope over a
    shifted window. -/
theorem sum_shift_succ_sub (f : ℕ → ℚ) (m n : ℕ) :
    (∑ k ∈ Finset.range n, (f (k + m + 1) - f (k + m)))
      = f (n + m) - f m := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have e1 : n + 1 + m = n + m + 1 := by ring
      rw [e1]
      ring

/-- The sum of two slack sequences splits. -/
theorem sum_add_seq (f g : ℕ → ℚ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (f k + g k))
      = (∑ k ∈ Finset.range n, f k)
        + ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      ring

/-- The difference of two slack sequences splits. -/
theorem sum_sub_seq (f g : ℕ → ℚ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (f k - g k))
      = (∑ k ∈ Finset.range n, f k)
        - ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      ring

/-- Negating a slack sequence negates its total. -/
theorem sum_neg_seq (f : ℕ → ℚ) (n : ℕ) :
    (∑ k ∈ Finset.range n, -f k)
      = -∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring

/-- Constant increments accumulate linearly: a window
    whose every increment is c drifts by n times c. -/
theorem sum_const_increment (f : ℕ → ℚ) (c : ℚ)
    (n : ℕ)
    (h : ∀ k ∈ Finset.range n, f (k + 1) - f k = c) :
    f n - f 0 = n * c := by
  have h1 : (∑ k ∈ Finset.range n, (f (k + 1) - f k))
      = ∑ _k ∈ Finset.range n, c :=
    Finset.sum_congr rfl h
  rw [sum_succ_sub] at h1
  rw [h1, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]

end Collatz.Community.Ledger.FiniteCoreSlackTelescoping
