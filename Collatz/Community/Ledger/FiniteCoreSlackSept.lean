import Mathlib

/- Finite-core slack sept budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackSext lands).
   Consumer: Ellison finite core / slack finite checks:
   seven consecutive blocks combine, excess splits, and
   slack transfers across a sept. Abstract rational
   algebra only; no external constant, absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackSept

/-- Seven block totals under their budgets combine. -/
theorem add_add_add_add_add_add_le (a b c d e f g x y z w u t r : ℚ)
    (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z) (hd : d ≤ w)
    (he : e ≤ u) (hf : f ≤ t) (hg : g ≤ r) :
    a + b + c + d + e + f + g ≤ x + y + z + w + u + t + r := by linarith

/-- Excess of a sept splits additively. -/
theorem excess_add (a b c d e f g x y z w u t r : ℚ) :
    (a + b + c + d + e + f + g) - (x + y + z + w + u + t + r)
      = (a - x) + (b - y) + (c - z) + (d - w) + (e - u)
        + (f - t) + (g - r) := by ring

/-- Slack transfers across the middle of a sept. -/
theorem transfer_le (a b c d e f g x y z w u t r s : ℚ)
    (ha : a + b + c + d ≤ x + y + z + w - s)
    (hb : e + f + g ≤ u + t + r + s) :
    a + b + c + d + e + f + g ≤ x + y + z + w + u + t + r := by linarith

/-- Sept budget iff first four fit the remainder. -/
theorem add_add_add_add_le_iff (a b c d e f g x : ℚ) :
    a + b + c + d + e + f + g ≤ x ↔ a + b + c + d ≤ x - (e + f + g) := by
  constructor <;> intro h <;> linarith

/-- Two-sided sept bound from component bounds. -/
theorem add_mem_Icc (a b c d e f g x y z w u t r p q k m n o j : ℚ)
    (ha : x ≤ a) (hb : y ≤ b) (hc : z ≤ c) (hd : w ≤ d)
    (he : u ≤ e) (hf : t ≤ f) (hg : r ≤ g)
    (hu : a ≤ p) (hv : b ≤ q) (hs : c ≤ k) (ht : d ≤ m)
    (hk : e ≤ n) (hm : f ≤ o) (hj : g ≤ j) :
    x + y + z + w + u + t + r ≤ a + b + c + d + e + f + g
      ∧ a + b + c + d + e + f + g ≤ p + q + k + m + n + o + j := by
  constructor <;> linarith

/-- Total sept excess bound from block excess bounds. -/
theorem excess_le (a b c d e f g x y z w u t r p q k m n o j : ℚ)
    (ha : a - x ≤ p) (hb : b - y ≤ q) (hc : c - z ≤ k)
    (hd : d - w ≤ m) (he : e - u ≤ n) (hf : f - t ≤ o)
    (hg : g - r ≤ j) :
    (a + b + c + d + e + f + g) - (x + y + z + w + u + t + r)
      ≤ p + q + k + m + n + o + j := by linarith

/-- Nonnegative later blocks cannot rescue a first-block overrun. -/
theorem le_of_add_add_add_add_add_add_le_of_nonneg
    (a b c d e f g x : ℚ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : a + b + c + d + e + f + g ≤ x) : a ≤ x := by
  linarith

end Collatz.Community.Ledger.FiniteCoreSlackSept
