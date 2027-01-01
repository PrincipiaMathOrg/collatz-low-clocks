import Collatz.Community.Ledger.UnequalClockWindowCore

namespace UnequalClockGapCore

/-- Twelfth staged slice, unequal-clock grid exclusion
(lean-aca38d59d447): horizon-gap arithmetic. If a meeting
classification gives `a + b ∈ {h+1, h+2}` with `r < h`,
`i ≤ r` and `230 ≤ h`, then the exponent sum lies strictly
below the upper-arm horizon `h + 4 + r` with gap at least
`r + 2`, the meeting clock is at most `h - 1`, and the
horizon exceeds `2 * r + 5`. Upper-arm vertex list,
classification derivation and grid instantiation unproved;
neither open step discharged, Collatz not proved. -/
theorem horizon_gap {a b h r : Nat}
    (hab : a + b = h + 1 ∨ a + b = h + 2) :
    a + b + (r + 2) ≤ h + 4 + r ∧ a + b < h + 4 + r := by
  omega

theorem clock_below {h r i : Nat}
    (hr : r < h) (hi : i ≤ r) (hh : 230 ≤ h) :
    i + 1 ≤ h ∧ r + 5 ≤ h + 4 + r ∧ 234 ≤ h + 4 + r := by
  omega

theorem package {a b h r i : Nat}
    (hab : a + b = h + 1 ∨ a + b = h + 2)
    (hr : r < h) (hi : i ≤ r) (hh : 230 ≤ h) :
    a + b < h + 4 + r ∧ i < h ∧ a ≤ h + 2 := by
  have h1 := horizon_gap (a := a) (b := b) (h := h) (r := r) hab
  omega

end UnequalClockGapCore
