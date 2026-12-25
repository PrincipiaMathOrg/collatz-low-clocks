import Mathlib
import Collatz.Community.Ledger.HPeelPowMod1024C
import Collatz.Community.Ledger.HPeelMod1024

/- HPeelPowMod1024D companion (lean-f). Abstract peel only; absorption NOT asserted, SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelPowMod1024D

theorem pow_three_two_hundred_fifty_six_mul_add_192_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 192)) % 1024 = 769 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 192 ≡ 769 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_193_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 193)) % 1024 = 259 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 193 ≡ 259 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_194_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 194)) % 1024 = 777 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 194 ≡ 777 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_195_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 195)) % 1024 = 283 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 195 ≡ 283 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_196_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 196)) % 1024 = 849 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 196 ≡ 849 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_197_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 197)) % 1024 = 499 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 197 ≡ 499 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_198_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 198)) % 1024 = 473 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 198 ≡ 473 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_199_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 199)) % 1024 = 395 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 199 ≡ 395 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_200_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 200)) % 1024 = 161 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 200 ≡ 161 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_201_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 201)) % 1024 = 483 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 201 ≡ 483 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_202_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 202)) % 1024 = 425 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 202 ≡ 425 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_203_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 203)) % 1024 = 251 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 203 ≡ 251 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_204_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 204)) % 1024 = 753 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 204 ≡ 753 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_205_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 205)) % 1024 = 211 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 205 ≡ 211 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_206_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 206)) % 1024 = 633 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 206 ≡ 633 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_207_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 207)) % 1024 = 875 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 207 ≡ 875 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_208_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 208)) % 1024 = 577 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 208 ≡ 577 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_209_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 209)) % 1024 = 707 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 209 ≡ 707 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_210_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 210)) % 1024 = 73 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 210 ≡ 73 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_211_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 211)) % 1024 = 219 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 211 ≡ 219 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_212_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 212)) % 1024 = 657 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 212 ≡ 657 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_213_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 213)) % 1024 = 947 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 213 ≡ 947 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_214_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 214)) % 1024 = 793 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 214 ≡ 793 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_215_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 215)) % 1024 = 331 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 215 ≡ 331 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_216_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 216)) % 1024 = 993 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 216 ≡ 993 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_217_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 217)) % 1024 = 931 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 217 ≡ 931 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_218_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 218)) % 1024 = 745 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 218 ≡ 745 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_219_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 219)) % 1024 = 187 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 219 ≡ 187 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_220_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 220)) % 1024 = 561 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 220 ≡ 561 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_221_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 221)) % 1024 = 659 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 221 ≡ 659 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_222_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 222)) % 1024 = 953 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 222 ≡ 953 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_223_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 223)) % 1024 = 811 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 223 ≡ 811 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_224_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 224)) % 1024 = 385 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 224 ≡ 385 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_225_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 225)) % 1024 = 131 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 225 ≡ 131 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_226_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 226)) % 1024 = 393 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 226 ≡ 393 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_227_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 227)) % 1024 = 155 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 227 ≡ 155 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_228_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 228)) % 1024 = 465 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 228 ≡ 465 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_229_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 229)) % 1024 = 371 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 229 ≡ 371 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_230_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 230)) % 1024 = 89 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 230 ≡ 89 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_231_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 231)) % 1024 = 267 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 231 ≡ 267 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_232_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 232)) % 1024 = 801 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 232 ≡ 801 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_233_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 233)) % 1024 = 355 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 233 ≡ 355 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_234_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 234)) % 1024 = 41 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 234 ≡ 41 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_235_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 235)) % 1024 = 123 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 235 ≡ 123 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_236_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 236)) % 1024 = 369 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 236 ≡ 369 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_237_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 237)) % 1024 = 83 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 237 ≡ 83 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_238_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 238)) % 1024 = 249 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 238 ≡ 249 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_239_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 239)) % 1024 = 747 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 239 ≡ 747 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_240_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 240)) % 1024 = 193 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 240 ≡ 193 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_241_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 241)) % 1024 = 579 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 241 ≡ 579 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_242_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 242)) % 1024 = 713 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 242 ≡ 713 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_243_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 243)) % 1024 = 91 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 243 ≡ 91 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_244_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 244)) % 1024 = 273 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 244 ≡ 273 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_245_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 245)) % 1024 = 819 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 245 ≡ 819 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_246_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 246)) % 1024 = 409 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 246 ≡ 409 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_247_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 247)) % 1024 = 203 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 247 ≡ 203 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_248_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 248)) % 1024 = 609 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 248 ≡ 609 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_249_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 249)) % 1024 = 803 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 249 ≡ 803 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_250_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 250)) % 1024 = 361 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 250 ≡ 361 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_251_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 251)) % 1024 = 59 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 251 ≡ 59 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_252_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 252)) % 1024 = 177 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 252 ≡ 177 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_253_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 253)) % 1024 = 531 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 253 ≡ 531 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_254_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 254)) % 1024 = 569 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 254 ≡ 569 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_255_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 255)) % 1024 = 683 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 255 ≡ 683 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

end Collatz.Community.Ledger.HPeelPowMod1024D
