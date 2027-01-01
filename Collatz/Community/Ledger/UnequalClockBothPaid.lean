import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.LowerCash150
import Collatz.Community.Ledger.UnequalClockRigidity
import Collatz.Community.Ledger.UnequalClockCash

/-!
# Both endpoints of the halving family are paid (n-4ee0ace044 §1)

For `v = 17 + 243k = 2^h w` with `h ≥ 230`, `B = 10 + 144k`, `9B - 1 = 89 + 1296k`, and any
`r` with `18·196609·3^h ≤ 2^(h+r)` and `2^r ∣ 3^(h+2) w - 1`:
* `196609 · T^150 B ≤ B` (`LowerCash150.lower_cash`, joshuaalsalihi);
* `196609 · T^(h+4+r) (9B-1) < B` (`UnequalClockCash.upper_cash`).
Both in terms of the core `shortcutStep`.
-/

namespace CollatzConjecture.UnequalClockBothPaid

open CollatzConjecture.UnequalClockRigidity

theorem T_eq : T = shortcutStep := eq_shortcutStep_of_mod_two fun _ => rfl

theorem both_paid {h w r k : ℕ} (hh : 230 ≤ h) (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    (hr : 18 * 196609 * 3 ^ h ≤ 2 ^ (h + r)) (hd : 2 ^ r ∣ 3 ^ (h + 2) * w - 1) :
    196609 * shortcutStep^[150] (10 + 144 * k) ≤ 10 + 144 * k ∧
    196609 * shortcutStep^[h + 4 + r] (89 + 1296 * k) < 10 + 144 * k := by
  constructor
  · apply LowerCash150.lower_cash
    rw [← hv]
    exact Dvd.dvd.mul_right (pow_dvd_pow 2 hh) w
  · have h27 : 2 ^ h * w % 27 = 17 := by omega
    have := UnequalClockCash.upper_cash hw hr h27 hd
    rw [T_eq] at this
    have e1 : (16 * (2 ^ h * w) - 5) / 3 = 89 + 1296 * k := by omega
    have e2 : (16 * (2 ^ h * w) - 2) / 27 = 10 + 144 * k := by omega
    rw [e1, e2] at this
    exact this

end CollatzConjecture.UnequalClockBothPaid
