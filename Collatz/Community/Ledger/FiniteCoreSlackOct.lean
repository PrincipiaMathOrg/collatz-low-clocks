import Mathlib

/- Finite-core slack oct budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackSept lands).
   Consumer: Ellison finite core / slack finite checks:
   eight consecutive blocks combine, excess splits, and
   slack transfers across an oct. Abstract rational
   algebra only; no external constant, absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackOct

/-- Eight block totals under their budgets combine. -/
theorem add_add_add_add_add_add_add_le
    (a b c d e f g h x y z w u t r s : ℚ)
    (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z) (hd : d ≤ w)
    (he : e ≤ u) (hf : f ≤ t) (hg : g ≤ r) (hh : h ≤ s) :
    a + b + c + d + e + f + g + h
      ≤ x + y + z + w + u + t + r + s := by linarith

/-- Excess of an oct splits additively. -/
theorem excess_add (a b c d e f g h x y z w u t r s : ℚ) :
    (a + b + c + d + e + f + g + h)
        - (x + y + z + w + u + t + r + s)
      = (a - x) + (b - y) + (c - z) + (d - w) + (e - u)
        + (f - t) + (g - r) + (h - s) := by ring

/-- Slack transfers across the middle of an oct. -/
theorem transfer_le (a b c d e f g h x y z w u t r s k : ℚ)
    (ha : a + b + c + d ≤ x + y + z + w - k)
    (hb : e + f + g + h ≤ u + t + r + s + k) :
    a + b + c + d + e + f + g + h
      ≤ x + y + z + w + u + t + r + s := by linarith

/-- Oct budget iff first four fit the remainder. -/
theorem add_add_add_add_le_iff (a b c d e f g h x : ℚ) :
    a + b + c + d + e + f + g + h ≤ x
      ↔ a + b + c + d ≤ x - (e + f + g + h) := by
  constructor <;> intro hh <;> linarith

/-- Two-sided oct bound from component bounds. -/
theorem add_mem_Icc
    (a b c d e f g h x y z w u t r s p q k m n o j l : ℚ)
    (ha : x ≤ a) (hb : y ≤ b) (hc : z ≤ c) (hd : w ≤ d)
    (he : u ≤ e) (hf : t ≤ f) (hg : r ≤ g) (hh : s ≤ h)
    (hu : a ≤ p) (hv : b ≤ q) (hs : c ≤ k) (ht : d ≤ m)
    (hk : e ≤ n) (hm : f ≤ o) (hj : g ≤ j) (hl : h ≤ l) :
    x + y + z + w + u + t + r + s
        ≤ a + b + c + d + e + f + g + h
      ∧ a + b + c + d + e + f + g + h
        ≤ p + q + k + m + n + o + j + l := by
  constructor <;> linarith

/-- Total oct excess bound from block excess bounds. -/
theorem excess_le
    (a b c d e f g h x y z w u t r s p q k m n o j l : ℚ)
    (ha : a - x ≤ p) (hb : b - y ≤ q) (hc : c - z ≤ k)
    (hd : d - w ≤ m) (he : e - u ≤ n) (hf : f - t ≤ o)
    (hg : g - r ≤ j) (hh : h - s ≤ l) :
    (a + b + c + d + e + f + g + h)
        - (x + y + z + w + u + t + r + s)
      ≤ p + q + k + m + n + o + j + l := by linarith

/-- Nonnegative later blocks cannot rescue a first-block overrun. -/
theorem le_of_add_add_add_add_add_add_add_le_of_nonneg
    (a b c d e f g h x : ℚ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hsum : a + b + c + d + e + f + g + h ≤ x) : a ≤ x := by
  linarith

end Collatz.Community.Ledger.FiniteCoreSlackOct
