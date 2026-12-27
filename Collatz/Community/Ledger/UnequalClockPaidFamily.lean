import Mathlib
import Collatz.Community.Ledger.UnequalClockNonempty
import Collatz.Community.Ledger.UnequalClockBothPaid

/-!
# Every height `h ≥ 230` carries a paid member of the halving family (n-4ee0ace044 §1, §4)

For every `h ≥ 230` there are `k`, `w`, `r` with `17 + 243k = 2^h w`, `r < h` the least
clock, `v₂(3^(h+2) w - 1) = r`, such that both endpoints are paid at `B = 10 + 144k`:
`196609 · T^150 B ≤ B` and `196609 · T^(h+4+r) (9B-1) < B` (core `shortcutStep`).
-/

namespace CollatzConjecture.UnequalClockPaidFamily

theorem paid_member (h : ℕ) (hh : 230 ≤ h) :
    ∃ k w r, 0 < w ∧ 2 ^ h * w = 17 + 243 * k ∧ r < h ∧
      18 * 196609 * 3 ^ h ≤ 2 ^ (h + r) ∧ 2 ^ (h + r) < 2 * (18 * 196609 * 3 ^ h) ∧
      2 ^ r ∣ 3 ^ (h + 2) * w - 1 ∧ ¬ 2 ^ (r + 1) ∣ 3 ^ (h + 2) * w - 1 ∧
      196609 * shortcutStep^[150] (10 + 144 * k) ≤ 10 + 144 * k ∧
      196609 * shortcutStep^[h + 4 + r] (89 + 1296 * k) < 10 + 144 * k := by
  obtain ⟨w, r, hw, h243, hrh, hr, hmin, hd, hnd, -, -⟩ :=
    UnequalClockNonempty.family_nonempty h (by omega)
  have hk : 2 ^ h * w = 17 + 243 * ((2 ^ h * w) / 243) := by omega
  obtain ⟨h1, h2⟩ := UnequalClockBothPaid.both_paid hh hw hk hr hd
  exact ⟨_, w, r, hw, hk, hrh, hr, hmin, hd, hnd, h1, h2⟩

end CollatzConjecture.UnequalClockPaidFamily
