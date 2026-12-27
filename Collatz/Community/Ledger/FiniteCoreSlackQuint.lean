import Mathlib

/- Finite-core slack quint budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackQuad lands).
   Consumer: Ellison finite core / slack finite checks:
   five consecutive blocks combine, excess splits, and
   slack transfers across a quint. Abstract rational
   algebra only; no external constant, absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackQuint

/-- Five block totals under their budgets combine. -/
theorem add_add_add_add_le (a b c d e x y z w v : ℚ)
    (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z) (hd : d ≤ w) (he : e ≤ v) :
    a + b + c + d + e ≤ x + y + z + w + v := by linarith

/-- Excess of a quint splits additively. -/
theorem excess_add (a b c d e x y z w v : ℚ) :
    (a + b + c + d + e) - (x + y + z + w + v)
      = (a - x) + (b - y) + (c - z) + (d - w) + (e - v) := by ring

/-- Slack transfers across the middle of a quint. -/
theorem transfer_le (a b c d e x y z w v t : ℚ)
    (ha : a + b ≤ x + y - t) (hb : c + d + e ≤ z + w + v + t) :
    a + b + c + d + e ≤ x + y + z + w + v := by linarith

/-- Quint budget iff first pair fits the remainder. -/
theorem add_add_le_iff (a b c d e x : ℚ) :
    a + b + c + d + e ≤ x ↔ a + b ≤ x - (c + d + e) := by
  constructor <;> intro h <;> linarith

/-- Two-sided quint bound from component bounds. -/
theorem add_mem_Icc (a b c d e x y z w v p q r s t : ℚ)
    (ha : x ≤ a) (hb : y ≤ b) (hc : z ≤ c) (hd : w ≤ d) (he : v ≤ e)
    (hu : a ≤ p) (hv : b ≤ q) (hs : c ≤ r) (ht : d ≤ s) (hk : e ≤ t) :
    x + y + z + w + v ≤ a + b + c + d + e
      ∧ a + b + c + d + e ≤ p + q + r + s + t := by
  constructor <;> linarith

/-- Total quint excess bound from block excess bounds. -/
theorem excess_le (a b c d e x y z w v p q r s t : ℚ)
    (ha : a - x ≤ p) (hb : b - y ≤ q) (hc : c - z ≤ r)
    (hd : d - w ≤ s) (he : e - v ≤ t) :
    (a + b + c + d + e) - (x + y + z + w + v) ≤ p + q + r + s + t := by linarith

/-- Nonnegative later blocks cannot rescue a first-block overrun. -/
theorem le_of_add_add_add_add_le_of_nonneg (a b c d e x : ℚ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : a + b + c + d + e ≤ x) : a ≤ x := by linarith

end Collatz.Community.Ledger.FiniteCoreSlackQuint
