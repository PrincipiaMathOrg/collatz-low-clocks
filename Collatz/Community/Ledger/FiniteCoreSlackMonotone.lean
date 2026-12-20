import Mathlib

/- Finite-core slack monotone-window bounds (lean-f prep,
   TwoSided landed 362aeac6).
   Consumer: Ellison finite core / slack finite checks.
   Monotone slack sequences have upward-closed bad sets
   and window totals sandwiched by endpoint budgets.
   Abstract rational algebra only; no external constant,
   absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackMonotone

open Finset

/-- Bad indices of a monotone slack sequence are upward
    closed. -/
theorem bad_upward (f : ℕ → ℚ) (hf : Monotone f)
    (t : ℚ) (a b : ℕ) (ha : t < f a) (hab : a ≤ b) :
    t < f b := by
  have h := hf hab
  linarith

/-- Good indices of a monotone slack sequence are
    downward closed. -/
theorem good_downward (f : ℕ → ℚ) (hf : Monotone f)
    (t : ℚ) (a b : ℕ) (hb : f b ≤ t) (hab : a ≤ b) :
    f a ≤ t := by
  have h := hf hab
  linarith

/-- A monotone window total is at most the window size
    times the value just past the window. -/
theorem sum_range_le_card_mul (f : ℕ → ℚ)
    (hf : Monotone f) (n : ℕ) :
    (∑ k ∈ Finset.range n, f k) ≤ n * f n := by
  calc (∑ k ∈ Finset.range n, f k)
      ≤ ∑ _k ∈ Finset.range n, f n :=
        Finset.sum_le_sum (fun k hk =>
          hf (le_of_lt (Finset.mem_range.mp hk)))
    _ = n * f n := by
        rw [Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]

/-- A monotone window total is at least the window size
    times the initial value. -/
theorem card_mul_le_sum_range (f : ℕ → ℚ)
    (hf : Monotone f) (n : ℕ) :
    n * f 0 ≤ ∑ k ∈ Finset.range n, f k := by
  calc n * f 0
      = ∑ _k ∈ Finset.range n, f 0 := by
        rw [Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range n, f k :=
        Finset.sum_le_sum (fun k _hk =>
          hf (Nat.zero_le k))

/-- Extending a monotone window by one index adds the
    endpoint slack. -/
theorem sum_range_succ_eq (f : ℕ → ℚ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), f k)
      = (∑ k ∈ Finset.range n, f k) + f n :=
  Finset.sum_range_succ f n

/-- Shifting a monotone slack sequence preserves
    monotonicity. -/
theorem monotone_shift (f : ℕ → ℚ) (hf : Monotone f)
    (m : ℕ) : Monotone (fun k => f (k + m)) := by
  intro a b hab
  apply hf
  omega

/-- Adding a constant slack offset preserves
    monotonicity. -/
theorem monotone_add_const (f : ℕ → ℚ)
    (hf : Monotone f) (c : ℚ) :
    Monotone (fun k => f k + c) := by
  intro a b hab
  have h := hf hab
  linarith

end Collatz.Community.Ledger.FiniteCoreSlackMonotone
