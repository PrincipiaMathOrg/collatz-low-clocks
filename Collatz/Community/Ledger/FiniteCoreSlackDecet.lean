import Mathlib

/- Finite-core slack decet budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackNonet lands).
   Consumer: Ellison finite core / slack finite checks:
   ten consecutive blocks combine, excess splits, and
   slack transfers across a decet. Abstract rational
   algebra only; no external constant, absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackDecet

/-- Ten block totals under their budgets combine. -/
theorem add_le (a b c d e f g h i j x y z w u t r s k l : ℚ)
    (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z) (hd : d ≤ w)
    (he : e ≤ u) (hf : f ≤ t) (hg : g ≤ r) (hh : h ≤ s)
    (hi : i ≤ k) (hj : j ≤ l) :
    a + b + c + d + e + f + g + h + i + j
      ≤ x + y + z + w + u + t + r + s + k + l := by linarith

/-- Excess of a decet splits additively. -/
theorem excess_add (a b c d e f g h i j x y z w u t r s k l : ℚ) :
    (a + b + c + d + e + f + g + h + i + j)
        - (x + y + z + w + u + t + r + s + k + l)
      = (a - x) + (b - y) + (c - z) + (d - w) + (e - u)
        + (f - t) + (g - r) + (h - s) + (i - k) + (j - l) := by ring

/-- Slack transfers across the middle of a decet. -/
theorem transfer_le (a b c d e f g h i j x y z w u t r s k l m : ℚ)
    (ha : a + b + c + d + e ≤ x + y + z + w + u - m)
    (hb : f + g + h + i + j ≤ t + r + s + k + l + m) :
    a + b + c + d + e + f + g + h + i + j
      ≤ x + y + z + w + u + t + r + s + k + l := by linarith

/-- Decet budget iff first five fit the remainder. -/
theorem le_iff (a b c d e f g h i j x : ℚ) :
    a + b + c + d + e + f + g + h + i + j ≤ x
      ↔ a + b + c + d + e ≤ x - (f + g + h + i + j) := by
  constructor <;> intro hh <;> linarith

/-- Nonnegative later blocks cannot rescue a first-block overrun. -/
theorem le_of_le_of_nonneg (a b c d e f g h i j x : ℚ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i)
    (hj : 0 ≤ j)
    (hsum : a + b + c + d + e + f + g + h + i + j ≤ x) : a ≤ x := by
  linarith

/-- Decet total is monotone in each block (first block shown). -/
theorem mono_first (a a' b c d e f g h i j : ℚ) (ha : a ≤ a') :
    a + b + c + d + e + f + g + h + i + j
      ≤ a' + b + c + d + e + f + g + h + i + j := by linarith

/-- Zero decet total. -/
theorem zero_total : (0 : ℚ) + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = 0 := by
  norm_num

end Collatz.Community.Ledger.FiniteCoreSlackDecet
