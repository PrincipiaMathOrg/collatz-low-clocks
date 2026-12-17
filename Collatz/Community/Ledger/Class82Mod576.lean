import Collatz.Community.Ledger.LiveMinDescent

/-!
# The class `82 mod 576` under the shortcut map

`T = shortcutStep`.  `T^6 (82 + 576 k) = 107 + 729 k` for every `k` (parity word of `82`
has four odd steps, slope `3^4 = 81`, `576 = 2^6 · 9`).  The image `107 + 729 k` is odd
exactly when `k` is even; one more step splits the class:
* `T^7 (82 + 1152 j) = 161 + 2187 j`  (`k = 2 j`, odd image, factor `3`),
* `T^7 (658 + 1152 j) = 418 + 729 j`  (`k = 2 j + 1`, even image, halved).
-/

namespace CollatzConjecture.Class82Mod576

private theorem reach {t a q b n : ℕ} (hb : shortcutStep^[t] a = b)
    (hs : shortcutSlope t a * q = n) (k : ℕ) :
    shortcutStep^[t] (a + 2 ^ t * (q * k)) = b + n * k := by
  rw [shortcutIterate_add_pow, hb, ← hs, mul_assoc]

theorem iter6 (k : ℕ) : shortcutStep^[6] (82 + 576 * k) = 107 + 729 * k := by
  have := reach (t := 6) (a := 82) (q := 9) (b := 107) (n := 729) (by decide) (by decide) k
  rw [show 82 + 576 * k = 82 + 2 ^ 6 * (9 * k) by ring, this]

theorem image_odd_iff (k : ℕ) : (107 + 729 * k) % 2 = 1 ↔ k % 2 = 0 := by omega

theorem iter7_even (j : ℕ) : shortcutStep^[7] (82 + 1152 * j) = 161 + 2187 * j := by
  have := reach (t := 7) (a := 82) (q := 9) (b := 161) (n := 2187) (by decide) (by decide) j
  rw [show 82 + 1152 * j = 82 + 2 ^ 7 * (9 * j) by ring, this]

theorem iter7_odd (j : ℕ) : shortcutStep^[7] (658 + 1152 * j) = 418 + 729 * j := by
  have := reach (t := 7) (a := 658) (q := 9) (b := 418) (n := 729) (by decide) (by decide) j
  rw [show 658 + 1152 * j = 658 + 2 ^ 7 * (9 * j) by ring, this]

end CollatzConjecture.Class82Mod576
