import Mathlib

/- Finite-core slack sext budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackQuint lands).
   Consumer: Ellison finite core / slack finite checks:
   six consecutive blocks combine, excess splits, and
   slack transfers across a sext. Abstract rational
   algebra only; no external constant, absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackSext

/-- Six block totals under their budgets combine. -/
theorem add_add_add_add_add_le (a b c d e f x y z w u t : ℚ)
    (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z) (hd : d ≤ w)
    (he : e ≤ u) (hf : f ≤ t) :
    a + b + c + d + e + f ≤ x + y + z + w + u + t := by linarith

/-- Excess of a sext splits additively. -/
theorem excess_add (a b c d e f x y z w u t : ℚ) :
    (a + b + c + d + e + f) - (x + y + z + w + u + t)
      = (a - x) + (b - y) + (c - z) + (d - w) + (e - u)
        + (f - t) := by ring

/-- Slack transfers across the middle of a sext. -/
theorem transfer_le (a b c d e f x y z w u t s : ℚ)
    (ha : a + b + c ≤ x + y + z - s)
    (hb : d + e + f ≤ w + u + t + s) :
    a + b + c + d + e + f ≤ x + y + z + w + u + t := by linarith

/-- Sext budget iff first triple fits the remainder. -/
theorem add_add_add_le_iff (a b c d e f x : ℚ) :
    a + b + c + d + e + f ≤ x ↔ a + b + c ≤ x - (d + e + f) := by
  constructor <;> intro h <;> linarith

/-- Two-sided sext bound from component bounds. -/
theorem add_mem_Icc (a b c d e f x y z w u t p q r s k m : ℚ)
    (ha : x ≤ a) (hb : y ≤ b) (hc : z ≤ c) (hd : w ≤ d)
    (he : u ≤ e) (hf : t ≤ f)
    (hu : a ≤ p) (hv : b ≤ q) (hs : c ≤ r) (ht : d ≤ s)
    (hk : e ≤ k) (hm : f ≤ m) :
    x + y + z + w + u + t ≤ a + b + c + d + e + f
      ∧ a + b + c + d + e + f ≤ p + q + r + s + k + m := by
  constructor <;> linarith

/-- Total sext excess bound from block excess bounds. -/
theorem excess_le (a b c d e f x y z w u t p q r s k m : ℚ)
    (ha : a - x ≤ p) (hb : b - y ≤ q) (hc : c - z ≤ r)
    (hd : d - w ≤ s) (he : e - u ≤ k) (hf : f - t ≤ m) :
    (a + b + c + d + e + f) - (x + y + z + w + u + t)
      ≤ p + q + r + s + k + m := by linarith

/-- Nonnegative later blocks cannot rescue a first-block overrun. -/
theorem le_of_add_add_add_add_add_le_of_nonneg (a b c d e f x : ℚ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : 0 ≤ f) (h : a + b + c + d + e + f ≤ x) : a ≤ x := by
  linarith

end Collatz.Community.Ledger.FiniteCoreSlackSext
