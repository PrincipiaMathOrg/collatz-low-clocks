import Collatz.Ledger.SignedShortcutClock
import Collatz.Ledger.OddMergerObstruction
import Collatz.Community.Ledger.WindowGuardSmallSepTail

/-!
# Endpoint word certificates for buyer and upper at `k = 81` (n-3c30a7dd4f)

* buyer: `86` shortcut steps send `7570 + 288·2^81·t` to `1 + 3^48·t`, with `46` odd steps.
* upper: `86` shortcut steps send `68129 + 9·288·2^81·t` to `1 + 3^44·t`, with `40` odd steps.
Proof: `T^86 7570 = 1` (`WindowGuardSmallSepTail.hit_one`) and `T^86 68129 = 1` by
kernel evaluation, then the affine law `shortcutIterate_add_pow` with slope `3^o`, using
`288·2^81 = 2^86·9` and `9·288·2^81 = 2^86·81`.
-/

namespace CollatzConjecture.EndpointWordK81

theorem odd_buyer : shortcutOddCount 86 7570 = 46 := by decide +kernel

theorem hit_upper : shortcutStep^[86] 68129 = 1 := by decide +kernel

theorem odd_upper : shortcutOddCount 86 68129 = 40 := by decide +kernel

theorem buyer (t : ℕ) : shortcutStep^[86] (7570 + 288 * 2 ^ 81 * t) = 1 + 3 ^ 48 * t := by
  have h := shortcutIterate_add_pow 86 7570 (9 * t)
  rw [shortcutSlope_eq_three_pow, WindowGuardSmallSepTail.hit_one, odd_buyer] at h
  rw [show 288 * 2 ^ 81 * t = 2 ^ 86 * (9 * t) by ring, h]
  ring

theorem upper (t : ℕ) :
    shortcutStep^[86] (68129 + 9 * 288 * 2 ^ 81 * t) = 1 + 3 ^ 44 * t := by
  have h := shortcutIterate_add_pow 86 68129 (81 * t)
  rw [shortcutSlope_eq_three_pow, hit_upper, odd_upper] at h
  rw [show 9 * 288 * 2 ^ 81 * t = 2 ^ 86 * (81 * t) by ring, h]
  ring

end CollatzConjecture.EndpointWordK81
