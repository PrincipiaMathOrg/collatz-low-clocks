import Mathlib

/- Finite-core slack quad budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackTriple lands).
   Consumer: Ellison finite core / slack finite checks:
   four consecutive blocks combine, excess splits, and
   slack transfers across a quad. Abstract rational
   algebra only; no external constant, absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackQuad

/-- Four block totals under their budgets combine. -/
theorem add_add_add_le (a b c d x y z w : ℚ)
    (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z) (hd : d ≤ w) :
    a + b + c + d ≤ x + y + z + w := by linarith

/-- Excess of a quad splits additively. -/
theorem excess_add (a b c d x y z w : ℚ) :
    (a + b + c + d) - (x + y + z + w)
      = (a - x) + (b - y) + (c - z) + (d - w) := by ring

/-- Slack transfers across the middle of a quad. -/
theorem transfer_le (a b c d x y z w t : ℚ)
    (ha : a + b ≤ x + y - t) (hb : c + d ≤ z + w + t) :
    a + b + c + d ≤ x + y + z + w := by linarith

/-- Quad budget iff first pair fits the remainder. -/
theorem add_add_le_iff (a b c d x : ℚ) :
    a + b + c + d ≤ x ↔ a + b ≤ x - (c + d) := by
  constructor <;> intro h <;> linarith

/-- Two-sided quad bound from component bounds. -/
theorem add_mem_Icc (a b c d x y z w u v s t : ℚ)
    (ha : x ≤ a) (hb : y ≤ b) (hc : z ≤ c) (hd : w ≤ d)
    (hu : a ≤ u) (hv : b ≤ v) (hs : c ≤ s) (ht : d ≤ t) :
    x + y + z + w ≤ a + b + c + d
      ∧ a + b + c + d ≤ u + v + s + t := by
  constructor <;> linarith

/-- Total quad excess bound from block excess bounds. -/
theorem excess_le (a b c d x y z w p q r s : ℚ)
    (ha : a - x ≤ p) (hb : b - y ≤ q)
    (hc : c - z ≤ r) (hd : d - w ≤ s) :
    (a + b + c + d) - (x + y + z + w) ≤ p + q + r + s := by linarith

/-- Nonnegative later blocks cannot rescue a first-block overrun. -/
theorem le_of_add_add_add_le_of_nonneg (a b c d x : ℚ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a + b + c + d ≤ x) : a ≤ x := by linarith

end Collatz.Community.Ledger.FiniteCoreSlackQuad
