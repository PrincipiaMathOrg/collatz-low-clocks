import Mathlib
import Collatz.Community.Ledger.BlockDriftLower

/-!
# A surviving row has at least 61% odd departures, up to the start height (n-a9bd8a5d1a §5D)

`T = shortcutStep`. If `x ≤ 2^ρ`, the first `L` values stay `≥ 16` and `T^L x ≥ 1`, then
`61 L ≤ 100 J + 61 ρ` with `J = oddCount L x`. This is the "at least 61% odd departures" premise of
assignment D, exact: the true rate is `1/log₂(49/16) = 0.6193…`, and `(49/16)^61 ≤ 2^100`.
-/

namespace CollatzConjecture.OddShare61

open CollatzConjecture.SignedPrefixGate

theorem odd_share {L ρ x : ℕ} (hx : x ≤ 2 ^ ρ)
    (h16 : ∀ i < L, 16 ≤ shortcutStep^[i] x) (h1 : 1 ≤ shortcutStep^[L] x) :
    61 * L ≤ 100 * oddCount L x + 61 * ρ := by
  set J := oddCount L x
  have g := BlockDriftLower.growth L x h16
  have a : 2 ^ (L + 4 * J) ≤ 49 ^ J * 2 ^ ρ :=
    calc 2 ^ (L + 4 * J) = 2 ^ L * 16 ^ J * 1 := by rw [pow_add, pow_mul]; norm_num
      _ ≤ 2 ^ L * 16 ^ J * shortcutStep^[L] x := Nat.mul_le_mul_left _ h1
      _ ≤ 49 ^ J * x := g
      _ ≤ 49 ^ J * 2 ^ ρ := Nat.mul_le_mul_left _ hx
  have b : 2 ^ (61 * (L + 4 * J)) ≤ 2 ^ (344 * J + 61 * ρ) :=
    calc 2 ^ (61 * (L + 4 * J)) = (2 ^ (L + 4 * J)) ^ 61 := by rw [← pow_mul, mul_comm]
      _ ≤ (49 ^ J * 2 ^ ρ) ^ 61 := Nat.pow_le_pow_left a 61
      _ = (49 ^ 61) ^ J * 2 ^ (61 * ρ) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm J 61, pow_mul, mul_comm ρ 61]
      _ ≤ (2 ^ 344) ^ J * 2 ^ (61 * ρ) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by
          rw [show (344 : ℕ) = 256 + 88 by rfl, pow_add]; norm_num) J)
      _ = 2 ^ (344 * J + 61 * ρ) := by rw [← pow_mul, ← pow_add]
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp b
  omega

end CollatzConjecture.OddShare61
