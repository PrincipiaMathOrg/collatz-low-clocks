import Mathlib

/- Finite-core slack scaling (lean-f prep, do-not-submit
   until FiniteCoreSlackUnion lands). Consumer: Ellison
   finite core / slack finite checks and lean-0906d98fb6c4:
   scaling slack by a positive rational scales totals and
   thresholds exactly. Abstract rational algebra only; no
   external constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackScale

open Finset

/-- Scaling every term by c scales the total by c. -/
theorem sum_scale (f : ℕ → ℚ) (c : ℚ) (s : Finset ℕ) :
    (∑ k ∈ s, c * f k) = c * ∑ k ∈ s, f k :=
  (Finset.mul_sum s f c).symm

/-- Bad indices for positively scaled slack at c * t are
    bad indices for the original slack at t. -/
theorem filter_bad_scale (f : ℕ → ℚ) (c t : ℚ)
    (hc : 0 < c) (s : Finset ℕ) :
    s.filter (fun k => c * t < c * f k)
      = s.filter (fun k => t < f k) := by
  apply Finset.filter_congr
  intro k _
  constructor
  · intro h
    exact lt_of_mul_lt_mul_left h hc.le
  · intro h
    exact mul_lt_mul_of_pos_left h hc

/-- Good indices for positively scaled slack at c * t are
    good indices for the original slack at t. -/
theorem filter_good_scale (f : ℕ → ℚ) (c t : ℚ)
    (hc : 0 < c) (s : Finset ℕ) :
    s.filter (fun k => c * f k ≤ c * t)
      = s.filter (fun k => f k ≤ t) := by
  apply Finset.filter_congr
  intro k _
  constructor
  · intro h
    exact le_of_mul_le_mul_left h hc
  · intro h
    exact mul_le_mul_of_nonneg_left h hc.le

/-- Bad count is invariant under positive scaling of slack
    and threshold together. -/
theorem card_bad_scale (f : ℕ → ℚ) (c t : ℚ)
    (hc : 0 < c) (s : Finset ℕ) :
    (s.filter (fun k => c * t < c * f k)).card
      = (s.filter (fun k => t < f k)).card := by
  rw [filter_bad_scale f c t hc s]

/-- Scaled bad total is c times the original bad total. -/
theorem bad_sum_scale (f : ℕ → ℚ) (c t : ℚ)
    (hc : 0 < c) (s : Finset ℕ) :
    (∑ k ∈ s.filter (fun k => c * t < c * f k), c * f k)
      = c * ∑ k ∈ s.filter (fun k => t < f k), f k := by
  rw [filter_bad_scale f c t hc s, sum_scale]

/-- A positively scaled total is within c * b iff the
    original total is within b. -/
theorem sum_scale_le_iff (f : ℕ → ℚ) (c b : ℚ)
    (hc : 0 < c) (s : Finset ℕ) :
    (∑ k ∈ s, c * f k) ≤ c * b
      ↔ (∑ k ∈ s, f k) ≤ b := by
  rw [sum_scale]
  constructor
  · intro h
    exact le_of_mul_le_mul_left h hc
  · intro h
    exact mul_le_mul_of_nonneg_left h hc.le

/-- Scaling by one changes nothing. -/
theorem sum_scale_one (f : ℕ → ℚ) (s : Finset ℕ) :
    (∑ k ∈ s, 1 * f k) = ∑ k ∈ s, f k := by
  simp

end Collatz.Community.Ledger.FiniteCoreSlackScale
