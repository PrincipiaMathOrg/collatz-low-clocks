import Mathlib

/- Finite-core slack undecet budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackDecet lands).
   Consumer: Ellison finite core / slack finite checks:
   11 consecutive blocks combine, excess splits, and
   slack transfers across a undecet. Abstract rational
   algebra only; no external constant, absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackUndecet

/-- Block totals under their budgets combine. -/
theorem add_le (a b c d e f g h i j k x y z w u t r s p q m : ℚ)
    (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z) (hd : d ≤ w) (he : e ≤ u) (hf : f ≤ t) (hg : g ≤ r) (hh : h ≤ s) (hi : i ≤ p) (hj : j ≤ q) (hk : k ≤ m) :
    a + b + c + d + e + f + g + h + i + j + k
      ≤ x + y + z + w + u + t + r + s + p + q + m := by linarith

/-- Excess splits additively. -/
theorem excess_add (a b c d e f g h i j k x y z w u t r s p q m : ℚ) :
    (a + b + c + d + e + f + g + h + i + j + k)
        - (x + y + z + w + u + t + r + s + p + q + m)
      = (a - x) + (b - y) + (c - z) + (d - w) + (e - u) + (f - t) + (g - r) + (h - s) + (i - p) + (j - q) + (k - m) := by ring

/-- Slack transfers across the middle. -/
theorem transfer_le (a b c d e f g h i j k x y z w u t r s p q m dlt : ℚ)
    (ha : a + b + c + d + e ≤ x + y + z + w + u - dlt)
    (hb : f + g + h + i + j + k ≤ t + r + s + p + q + m + dlt) :
    a + b + c + d + e + f + g + h + i + j + k
      ≤ x + y + z + w + u + t + r + s + p + q + m := by linarith

/-- Budget iff first part fits the remainder. -/
theorem le_iff (a b c d e f g h i j k x : ℚ) :
    a + b + c + d + e + f + g + h + i + j + k ≤ x
      ↔ a + b + c + d + e ≤ x - (f + g + h + i + j + k) := by
  constructor <;> intro hh <;> linarith

/-- Nonnegative later blocks cannot rescue a first-block overrun. -/
theorem le_of_le_of_nonneg (a b c d e f g h i j k x : ℚ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hsum : a + b + c + d + e + f + g + h + i + j + k ≤ x) : a ≤ x := by
  linarith

/-- Total is monotone in the first block. -/
theorem mono_first (a a' b c d e f g h i j k : ℚ) (ha : a ≤ a') :
    a + b + c + d + e + f + g + h + i + j + k
      ≤ a' + b + c + d + e + f + g + h + i + j + k := by linarith

/-- Zero total. -/
theorem zero_total : (0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 : ℚ) = 0 := by
  norm_num

end Collatz.Community.Ledger.FiniteCoreSlackUndecet
