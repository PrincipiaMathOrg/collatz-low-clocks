import Collatz.Community.Ledger.PairedHalvingOne

/-!
# Odd t near the 2-adic point -1: one receiver on half of every shell

Write t + 1 = 2^(k+3) w with w = 3^(k+3) mod 4 (so w is odd), and put M = 2^k w. The receiver
v = 9M - 1 has both arms strictly ahead of the arms of t, in the same orientation:

* the arm t passes 3^(k+3) w - 1 at time k+3, the arm v passes 3^(k+2) w - 1 at time k, and with
  3^(k+2) w = 4s+3 both reach 3s+2 two steps later (`PairedHalvingOne.exit_high`, `exit_low`),
  so T^(k+5) t = T^(k+2) v;
* the arm 9t+2 = 72M - 7 reaches 81M - 7 = 9v+2 in three steps.

So `PairedHalvingOne.Paid t` holds, the hypothesis of `PowerPairedClock.Least.either`: such t is
never the least opposite pair. The family is uniform in the shell index k + 3 around t = -1.
-/

namespace CollatzConjecture.PairedOddMinusOne

open Function PairedHalvingOne

/-- The arm 9t+2 = 72M - 7 reaches 81M - 7 in three steps. -/
theorem nine_arm (M : ℕ) (hM : 0 < M) :
    shortcutStep^[3] (72 * M - 7) = 81 * M - 7 := by
  show shortcutStep (shortcutStep (shortcutStep (72 * M - 7))) = 81 * M - 7
  rw [show 72 * M - 7 = 2 * (36 * M - 4) + 1 by omega, shortcutStep_two_mul_add_one,
    show 3 * (36 * M - 4) + 2 = 2 * (54 * M - 5) by omega, shortcutStep_two_mul,
    show 54 * M - 5 = 2 * (27 * M - 3) + 1 by omega, shortcutStep_two_mul_add_one]
  omega

/-- **Uniform family at -1.** If t + 1 = 2^(k+3) w with w = 3^(k+3) mod 4, the receiver
9 * 2^k * w - 1 pays t. -/
theorem minus_one (k w t : ℕ) (ht : t + 1 = 2 ^ (k + 3) * w)
    (hw : w % 4 = 3 ^ (k + 3) % 4) : Paid t := by
  have a2 : 3 ^ (k + 2) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
  have e3 : 3 ^ (k + 3) = 3 * 3 ^ (k + 2) := by ring
  have hw' : w % 4 = (3 * (3 ^ (k + 2) % 4)) % 4 := by rw [hw, e3, Nat.mul_mod]
  have w0 : 0 < w := by omega
  have y3 : (3 ^ (k + 2) * w) % 4 = 3 := by
    rw [Nat.mul_mod, hw']
    have : 3 ^ (k + 2) % 4 = 1 ∨ 3 ^ (k + 2) % 4 = 3 := by omega
    rcases this with h | h <;> rw [h]
  obtain ⟨s, hs⟩ : ∃ s, 3 ^ (k + 2) * w = 4 * s + 3 := ⟨(3 ^ (k + 2) * w) / 4, by omega⟩
  have y9 : 9 ≤ 3 ^ (k + 2) * w := by
    have : 9 ≤ 3 ^ (k + 2) :=
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 9 ≤ 3 ^ (k + 2) := this
      _ ≤ 3 ^ (k + 2) * w := Nat.le_mul_of_pos_right _ w0
  have M0 : 0 < 2 ^ k * w := Nat.mul_pos (by positivity) w0
  have e8 : 2 ^ (k + 3) * w = 8 * (2 ^ k * w) := by ring
  have tdef : t = 2 ^ (k + 3) * w - 1 := by omega
  have harm : shortcutStep^[k + 5] t = 3 * s + 2 := by
    rw [show k + 5 = 2 + (k + 3) by ring, iterate_add_apply, tdef,
      shortcutIterate_two_pow_mul_sub_one,
      show 3 ^ (k + 3) * w - 1 = 12 * s + 8 by
        rw [show 3 ^ (k + 3) * w = 3 * (3 ^ (k + 2) * w) by ring, hs]; omega,
      exit_high]
  have varm : shortcutStep^[k + 2] (9 * (2 ^ k * w) - 1) = 3 * s + 2 := by
    rw [show k + 2 = 2 + k by ring, iterate_add_apply,
      show 9 * (2 ^ k * w) = 2 ^ k * (9 * w) by ring, shortcutIterate_two_pow_mul_sub_one,
      show 3 ^ k * (9 * w) - 1 = 4 * s + 2 by
        rw [show 3 ^ k * (9 * w) = 3 ^ (k + 2) * w by ring, hs]; omega,
      exit_low]
  have nine : 9 * t + 2 = 72 * (2 ^ k * w) - 7 := by omega
  refine ⟨9 * (2 ^ k * w) - 1, by omega,
    Or.inl ⟨⟨k + 5, k + 2, by omega, ?_, ?_⟩, ⟨3, 0, by omega, ?_, ?_⟩⟩⟩
  · rw [harm, varm]
  · rw [harm]; omega
  · rw [nine, nine_arm _ M0, iterate_zero_apply]; omega
  · rw [nine, nine_arm _ M0]; omega

#print axioms nine_arm
#print axioms minus_one

end CollatzConjecture.PairedOddMinusOne
