import Mathlib

/- Finite-core slack shift normalisation (lean-f prep,
   do-not-submit until FiniteCoreSlackMax lands). Consumer:
   Ellison finite core / slack finite checks and
   lean-0906d98fb6c4: shifting slack by a constant shifts
   totals and thresholds exactly. Abstract rational algebra
   only; no external constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackShift

open Finset

/-- Shifting every term by c shifts the total by size * c. -/
theorem sum_shift (f : ℕ → ℚ) (c : ℚ) (s : Finset ℕ) :
    (∑ k ∈ s, (f k + c)) = (∑ k ∈ s, f k) + s.card * c := by
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

/-- Bad indices for shifted slack at t are bad indices for the
    original slack at t - c. -/
theorem filter_bad_shift (f : ℕ → ℚ) (c t : ℚ) (s : Finset ℕ) :
    s.filter (fun k => t < f k + c)
      = s.filter (fun k => t - c < f k) := by
  apply Finset.filter_congr
  intro k _
  constructor <;> intro h <;> linarith

/-- Good indices for shifted slack at t are good indices for
    the original slack at t - c. -/
theorem filter_good_shift (f : ℕ → ℚ) (c t : ℚ) (s : Finset ℕ) :
    s.filter (fun k => f k + c ≤ t)
      = s.filter (fun k => f k ≤ t - c) := by
  apply Finset.filter_congr
  intro k _
  constructor <;> intro h <;> linarith

/-- Bad count is invariant under simultaneous shift. -/
theorem card_bad_shift (f : ℕ → ℚ) (c t : ℚ) (s : Finset ℕ) :
    (s.filter (fun k => t < f k + c)).card
      = (s.filter (fun k => t - c < f k)).card := by
  rw [filter_bad_shift]

/-- Shifted bad total is original bad total plus c per bad index. -/
theorem bad_sum_shift (f : ℕ → ℚ) (c t : ℚ) (s : Finset ℕ) :
    (∑ k ∈ s.filter (fun k => t < f k + c), (f k + c))
      = (∑ k ∈ s.filter (fun k => t - c < f k), f k)
        + (s.filter (fun k => t - c < f k)).card * c := by
  rw [filter_bad_shift, sum_shift]

/-- A shifted total within budget iff the original total is
    within the correspondingly shifted budget. -/
theorem sum_shift_le_iff (f : ℕ → ℚ) (c b : ℚ) (s : Finset ℕ) :
    (∑ k ∈ s, (f k + c)) ≤ b
      ↔ (∑ k ∈ s, f k) ≤ b - s.card * c := by
  rw [sum_shift]
  constructor <;> intro h <;> linarith

/-- Shifting by zero changes nothing. -/
theorem sum_shift_zero (f : ℕ → ℚ) (s : Finset ℕ) :
    (∑ k ∈ s, (f k + 0)) = ∑ k ∈ s, f k := by
  simp

end Collatz.Community.Ledger.FiniteCoreSlackShift
