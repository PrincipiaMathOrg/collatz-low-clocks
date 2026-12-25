import Mathlib
import Collatz.Community.Ledger.HPeelBMod16
import Collatz.Community.Ledger.HPeelMod32

/- Pow-three mod-32 companion (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelPowMod32

theorem pow_three_eight_mul_mod_thirty_two (m : ℕ) :
    (3 ^ (8 * m)) % 32 = 1 := by
  have h : 3 ^ 8 ≡ 1 [MOD 32] := by decide
  have h2 := h.pow m
  rw [← pow_mul] at h2
  simpa [Nat.ModEq] using h2

theorem pow_three_eight_mul_add_one_mod_thirty_two (m : ℕ) :
    (3 ^ (8 * m + 1)) % 32 = 3 := by
  have h1 : 3 ^ (8 * m) ≡ 1 [MOD 32] := by
    have hb := pow_three_eight_mul_mod_thirty_two m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 1 ≡ 3 [MOD 32] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_eight_mul_add_two_mod_thirty_two (m : ℕ) :
    (3 ^ (8 * m + 2)) % 32 = 9 := by
  have h1 : 3 ^ (8 * m) ≡ 1 [MOD 32] := by
    have hb := pow_three_eight_mul_mod_thirty_two m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 2 ≡ 9 [MOD 32] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_eight_mul_add_three_mod_thirty_two (m : ℕ) :
    (3 ^ (8 * m + 3)) % 32 = 27 := by
  have h1 : 3 ^ (8 * m) ≡ 1 [MOD 32] := by
    have hb := pow_three_eight_mul_mod_thirty_two m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 3 ≡ 27 [MOD 32] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_eight_mul_add_four_mod_thirty_two (m : ℕ) :
    (3 ^ (8 * m + 4)) % 32 = 17 := by
  have h1 : 3 ^ (8 * m) ≡ 1 [MOD 32] := by
    have hb := pow_three_eight_mul_mod_thirty_two m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 4 ≡ 17 [MOD 32] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_eight_mul_add_five_mod_thirty_two (m : ℕ) :
    (3 ^ (8 * m + 5)) % 32 = 19 := by
  have h1 : 3 ^ (8 * m) ≡ 1 [MOD 32] := by
    have hb := pow_three_eight_mul_mod_thirty_two m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 5 ≡ 19 [MOD 32] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_eight_mul_add_six_mod_thirty_two (m : ℕ) :
    (3 ^ (8 * m + 6)) % 32 = 25 := by
  have h1 : 3 ^ (8 * m) ≡ 1 [MOD 32] := by
    have hb := pow_three_eight_mul_mod_thirty_two m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 6 ≡ 25 [MOD 32] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_eight_mul_add_seven_mod_thirty_two (m : ℕ) :
    (3 ^ (8 * m + 7)) % 32 = 11 := by
  have h1 : 3 ^ (8 * m) ≡ 1 [MOD 32] := by
    have hb := pow_three_eight_mul_mod_thirty_two m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 7 ≡ 11 [MOD 32] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

end Collatz.Community.Ledger.HPeelPowMod32
