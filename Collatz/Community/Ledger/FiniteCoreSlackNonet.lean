import Mathlib

/- Finite-core slack nonet budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackOct lands).
   Consumer: Ellison finite core / slack finite checks:
   nine consecutive blocks combine, excess splits, and
   slack transfers across a nonet. Abstract rational
   algebra only; no external constant, absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackNonet

/-- Nine block totals under their budgets combine. -/
theorem add_add_add_add_add_add_add_add_le
    (a b c d e f g h i x y z w u t r s j : ℚ)
    (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z) (hd : d ≤ w)
    (he : e ≤ u) (hf : f ≤ t) (hg : g ≤ r) (hh : h ≤ s)
    (hi : i ≤ j) :
    a + b + c + d + e + f + g + h + i
      ≤ x + y + z + w + u + t + r + s + j := by linarith

/-- Excess of a nonet splits additively. -/
theorem excess_add (a b c d e f g h i x y z w u t r s j : ℚ) :
    (a + b + c + d + e + f + g + h + i)
        - (x + y + z + w + u + t + r + s + j)
      = (a - x) + (b - y) + (c - z) + (d - w) + (e - u)
        + (f - t) + (g - r) + (h - s) + (i - j) := by ring

/-- Slack transfers across the middle of a nonet. -/
theorem transfer_le (a b c d e f g h i x y z w u t r s j k : ℚ)
    (ha : a + b + c + d ≤ x + y + z + w - k)
    (hb : e + f + g + h + i ≤ u + t + r + s + j + k) :
    a + b + c + d + e + f + g + h + i
      ≤ x + y + z + w + u + t + r + s + j := by linarith

/-- Nonet budget iff first four fit the remainder. -/
theorem add_add_add_add_le_iff (a b c d e f g h i x : ℚ) :
    a + b + c + d + e + f + g + h + i ≤ x
      ↔ a + b + c + d ≤ x - (e + f + g + h + i) := by
  constructor <;> intro hh <;> linarith

/-- Two-sided nonet bound from component bounds. -/
theorem add_mem_Icc
    (a b c d e f g h i x y z w u t r s j p q k m n o l v : ℚ)
    (ha : x ≤ a) (hb : y ≤ b) (hc : z ≤ c) (hd : w ≤ d)
    (he : u ≤ e) (hf : t ≤ f) (hg : r ≤ g) (hh : s ≤ h)
    (hi : j ≤ i)
    (hu : a ≤ p) (hv : b ≤ q) (hs : c ≤ k) (ht : d ≤ m)
    (hk : e ≤ n) (hm : f ≤ o) (hj : g ≤ l) (hl : h ≤ v)
    (hw : i ≤ v + p) :
    x + y + z + w + u + t + r + s + j
        ≤ a + b + c + d + e + f + g + h + i
      ∧ a + b + c + d + e + f + g + h + i
        ≤ p + q + k + m + n + o + l + v + (v + p) := by
  constructor <;> linarith

/-- Total nonet excess bound from block excess bounds. -/
theorem excess_le
    (a b c d e f g h i x y z w u t r s j p q k m n o l v : ℚ)
    (ha : a - x ≤ p) (hb : b - y ≤ q) (hc : c - z ≤ k)
    (hd : d - w ≤ m) (he : e - u ≤ n) (hf : f - t ≤ o)
    (hg : g - r ≤ l) (hh : h - s ≤ v) (hi : i - j ≤ p) :
    (a + b + c + d + e + f + g + h + i)
        - (x + y + z + w + u + t + r + s + j)
      ≤ p + q + k + m + n + o + l + v + p := by linarith

/-- Nonnegative later blocks cannot rescue a first-block overrun. -/
theorem le_of_add_add_add_add_add_add_add_add_le_of_nonneg
    (a b c d e f g h i x : ℚ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i)
    (hsum : a + b + c + d + e + f + g + h + i ≤ x) : a ≤ x := by
  linarith

end Collatz.Community.Ledger.FiniteCoreSlackNonet
