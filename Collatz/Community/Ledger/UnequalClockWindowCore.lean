import Collatz.Community.Ledger.UnequalClockSignCore

namespace UnequalClockWindowCore

/-- Eleventh staged slice, unequal-clock grid exclusion
(lean-aca38d59d447): exponent-window arithmetic. If a
meeting classification gives `a + b ∈ {h+1, h+2}` with
`r < h`, `i ≤ r`, `230 ≤ h` and `7 * d * 3^r < w` for
positive `d`, then each exponent is at most `h + 2`, at
least one exponent exceeds `h / 2`, the meeting clock is
below `h`, and `3^r < w`. Upper-arm vertex list,
classification derivation and grid instantiation unproved;
neither open step discharged, Collatz not proved. -/
theorem window_bounds {a b h r i d w : Nat}
    (hab : a + b = h + 1 ∨ a + b = h + 2)
    (hr : r < h) (hi : i ≤ r) (hh : 230 ≤ h)
    (hd : 0 < d) (hw : 7 * d * 3 ^ r < w) :
    a ≤ h + 2 ∧ b ≤ h + 2 ∧ (h / 2 < a ∨ h / 2 < b) := by
  omega

theorem clock_and_grid {a b h r i d w : Nat}
    (hab : a + b = h + 1 ∨ a + b = h + 2)
    (hr : r < h) (hi : i ≤ r) (hh : 230 ≤ h)
    (hd : 0 < d) (hw : 7 * d * 3 ^ r < w) :
    i < h ∧ 3 ^ r < w ∧ 7 * 3 ^ r < w := by
  have hpow : 0 < 3 ^ r := pow_pos (by norm_num) r
  refine ⟨by omega, by nlinarith, by nlinarith⟩

theorem package {a b h r i d w : Nat}
    (hab : a + b = h + 1 ∨ a + b = h + 2)
    (hr : r < h) (hi : i ≤ r) (hh : 230 ≤ h)
    (hd : 0 < d) (hw : 7 * d * 3 ^ r < w) :
    (a ≤ h + 2 ∧ b ≤ h + 2) ∧ i < h ∧ 3 ^ r < w := by
  have h1 := window_bounds hab hr hi hh hd hw
  have h2 := clock_and_grid hab hr hi hh hd hw
  exact ⟨⟨h1.1, h1.2.1⟩, h2.1, h2.2.1⟩

end UnequalClockWindowCore
