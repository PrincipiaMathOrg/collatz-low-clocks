import Collatz.Community.Ledger.ShadowClockSmall

/-!
# Slope = `3^odd` bridge

The ledger's `shortcutSlope j x` (the translation factor of `j` shortcut steps) equals
`3^(odd j x)`, with `odd` from `ShadowClockFArithmetic`. Consequences:
* `clock_iff_slope`: `ShadowClockFArithmetic.Clock p i ↔ 196609 · shortcutSlope i p < 2^i`;
* `safe_iff_slope`: the receiver safety test `4·2^i < 9·3^(odd i x)` is the bridge-word test
  `4·2^i < 9·shortcutSlope i x`;
* `affine_slope`: `2^τ · T^τ c = shortcutSlope τ c · c + R τ c`.

The 171 bridge certificates (minimum ratio 729/128) of n-f7cc4e28fc are not checked here.
-/

namespace CollatzConjecture.ShadowSlopeBridge

open ShadowClockFArithmetic (odd Clock)
open ShadowClockSmall (R affine)

theorem slope_eq (j : ℕ) : ∀ x, shortcutSlope j x = 3 ^ odd j x := by
  induction j with
  | zero => intro x; simp [shortcutSlope, odd]
  | succ j ih =>
      intro x
      rw [shortcutSlope.eq_2, odd.eq_2, ih, pow_add]
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · rw [if_pos (Nat.even_iff.mpr h), h]; ring
      · rw [if_neg (by rw [Nat.even_iff]; omega), h]; ring

theorem clock_iff_slope (p i : ℕ) : Clock p i ↔ 196609 * shortcutSlope i p < 2 ^ i := by
  show 196609 * 3 ^ odd i p < 2 ^ i ↔ _
  rw [slope_eq]

theorem safe_iff_slope (x i : ℕ) : 4 * 2 ^ i < 9 * 3 ^ odd i x ↔ 4 * 2 ^ i < 9 * shortcutSlope i x := by
  rw [slope_eq]

theorem affine_slope (τ c : ℕ) : 2 ^ τ * shortcutStep^[τ] c = shortcutSlope τ c * c + R τ c := by
  rw [slope_eq]; exact affine τ c

end CollatzConjecture.ShadowSlopeBridge
