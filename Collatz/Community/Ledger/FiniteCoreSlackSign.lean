import Mathlib

/- Finite-core slack sign splits (lean-f prep,
   do-not-submit until FiniteCoreSlackClamp lands).
   Consumer: Ellison finite core / slack finite checks:
   positive and negative parts of a block total.
   Abstract rational algebra only; no external
   constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackSign

/-- Positive part is nonnegative. -/
theorem pos_nonneg (a : ℚ) : 0 ≤ max a 0 :=
  le_max_right a 0

/-- Negative part magnitude is nonnegative. -/
theorem neg_nonneg (a : ℚ) : 0 ≤ max (-a) 0 :=
  le_max_right (-a) 0

/-- A total is its positive part minus negative part. -/
theorem eq_pos_sub_neg (a : ℚ) :
    a = max a 0 - max (-a) 0 := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -a ≤ 0)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith : (0:ℚ) ≤ -a)]; ring

/-- Absolute value is positive plus negative parts. -/
theorem abs_eq_pos_add_neg (a : ℚ) :
    |a| = max a 0 + max (-a) 0 := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h, max_eq_left h,
      max_eq_right (by linarith : -a ≤ 0)]; ring
  · rw [abs_of_nonpos h, max_eq_right h,
      max_eq_left (by linarith : (0:ℚ) ≤ -a)]; ring

/-- Positive part dominates the total. -/
theorem le_pos (a : ℚ) : a ≤ max a 0 := le_max_left a 0

/-- Negative part dominates the negated total. -/
theorem neg_le_neg_part (a : ℚ) : -a ≤ max (-a) 0 :=
  le_max_left (-a) 0

/-- Positive parts sum bound for two blocks. -/
theorem pos_add_pos_nonneg (a b : ℚ) :
    0 ≤ max a 0 + max b 0 := by
  have h1 := le_max_right a 0
  have h2 := le_max_right b 0
  linarith

end Collatz.Community.Ledger.FiniteCoreSlackSign
