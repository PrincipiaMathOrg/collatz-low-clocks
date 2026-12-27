import Mathlib
import Collatz.Community.Ledger.BlockDriftLower

/-!
# Sharp odd share of a surviving row (n-a9bd8a5d1a §5D premise)

`T = shortcutStep`. If `x ≤ 2^ρ`, the first `L` values stay `≥ 16` and `T^L x ≥ 1`, then
`619 L ≤ 1000 J + 619 ρ` with `J = oddCount L x` (`(49/16)^619 ≤ 2^1000`; true rate
`1/log₂(49/16) = 0.61931…`). Consequently, once `619 ρ ≤ 9 L`, the row has at least 61% odd
departures: `61 L ≤ 100 J`, the hypothesis `hV` of `ShortWordCollision.collision`.
-/

set_option exponentiation.threshold 4000

namespace CollatzConjecture.OddShareSharp

open CollatzConjecture.SignedPrefixGate

theorem key : (49 : ℕ) ^ 619 ≤ 2 ^ 3476 := by norm_num

theorem odd_share_sharp {L ρ x : ℕ} (hx : x ≤ 2 ^ ρ)
    (h16 : ∀ i < L, 16 ≤ shortcutStep^[i] x) (h1 : 1 ≤ shortcutStep^[L] x) :
    619 * L ≤ 1000 * oddCount L x + 619 * ρ := by
  set J := oddCount L x
  have g := BlockDriftLower.growth L x h16
  have a : 2 ^ (L + 4 * J) ≤ 49 ^ J * 2 ^ ρ :=
    calc 2 ^ (L + 4 * J) = 2 ^ L * 16 ^ J * 1 := by rw [pow_add, pow_mul]; norm_num
      _ ≤ 2 ^ L * 16 ^ J * shortcutStep^[L] x := Nat.mul_le_mul_left _ h1
      _ ≤ 49 ^ J * x := g
      _ ≤ 49 ^ J * 2 ^ ρ := Nat.mul_le_mul_left _ hx
  have b : 2 ^ (619 * (L + 4 * J)) ≤ 2 ^ (3476 * J + 619 * ρ) :=
    calc 2 ^ (619 * (L + 4 * J)) = (2 ^ (L + 4 * J)) ^ 619 := by rw [← pow_mul, mul_comm]
      _ ≤ (49 ^ J * 2 ^ ρ) ^ 619 := Nat.pow_le_pow_left a 619
      _ = (49 ^ 619) ^ J * 2 ^ (619 * ρ) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm J 619, pow_mul, mul_comm ρ 619]
      _ ≤ (2 ^ 3476) ^ J * 2 ^ (619 * ρ) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left key J)
      _ = 2 ^ (3476 * J + 619 * ρ) := by rw [← pow_mul, ← pow_add]
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp b
  omega

/-- **61% once the window is long.** If moreover `619 ρ ≤ 9 L`, then `61 L ≤ 100 J`. -/
theorem odd_share_61 {L ρ x : ℕ} (hx : x ≤ 2 ^ ρ)
    (h16 : ∀ i < L, 16 ≤ shortcutStep^[i] x) (h1 : 1 ≤ shortcutStep^[L] x)
    (hL : 619 * ρ ≤ 9 * L) : 61 * L ≤ 100 * oddCount L x := by
  have := odd_share_sharp hx h16 h1
  omega

end CollatzConjecture.OddShareSharp
