import Mathlib
import Collatz.Community.Ledger.CarryBound
import Collatz.Community.Ledger.RatioUpper

/-!
# Two-sided frequency bounds for positive cycles

`no_even_cycle`: a periodic point with period `p ≥ 1` and no odd step is `0`.
`cycle_freq`: a positive periodic point `x` (`T^p x = x`, `p ≥ 1`) whose orbit stays `≥ N ≥ 1`
has `K ≥ 1` odd steps and `3^K < 2^p ≤ (3 + 1/N)^K`. The lower inequality is the
sign-sensitive `StrictCarry` (false for `3x - 1`, whose cycles have `3^K > 2^p`).
-/

namespace CollatzConjecture.CycleBounds


open CollatzConjecture.SignedPrefixGate

theorem no_even_cycle {p x : ℕ} (hp : 1 ≤ p) (hx : shortcutStep^[p] x = x)
    (hK : oddCount p x = 0) : x = 0 := by
  have h := CarryBound.carry_bound p x
  rw [hx, hK, pow_zero, one_mul, Nat.sub_zero] at h
  have h2 : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  nlinarith

theorem cycle_freq (N : ℕ) (hN : 1 ≤ N) {p x : ℕ} (hp : 1 ≤ p) (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x) (horb : ∀ i < p, N ≤ shortcutStep^[i] x) :
    1 ≤ oddCount p x ∧ 3 ^ oddCount p x < 2 ^ p ∧
      (2 : ℝ) ^ p ≤ (3 + 1 / (N : ℝ)) ^ oddCount p x := by
  have hK : 1 ≤ oddCount p x := by
    rcases Nat.eq_zero_or_pos (oddCount p x) with h | h
    · exact absurd (no_even_cycle hp hx h) (by omega)
    · exact h
  exact ⟨hK, StrictCarry.cycle_pow hx hK, RatioUpper.cycle_upper N hN hx0 hx horb⟩

end CollatzConjecture.CycleBounds
