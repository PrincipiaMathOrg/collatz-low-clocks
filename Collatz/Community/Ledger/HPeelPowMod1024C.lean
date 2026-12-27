import Mathlib
import Collatz.Community.Ledger.HPeelPowMod1024B
import Collatz.Community.Ledger.HPeelMod1024

/- HPeelPowMod1024C companion (lean-f). Abstract peel only; absorption NOT asserted, SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelPowMod1024C

theorem pow_three_two_hundred_fifty_six_mul_add_128_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 128)) % 1024 = 513 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 128 ≡ 513 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_129_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 129)) % 1024 = 515 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 129 ≡ 515 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_130_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 130)) % 1024 = 521 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 130 ≡ 521 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_131_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 131)) % 1024 = 539 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 131 ≡ 539 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_132_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 132)) % 1024 = 593 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 132 ≡ 593 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_133_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 133)) % 1024 = 755 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 133 ≡ 755 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_134_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 134)) % 1024 = 217 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 134 ≡ 217 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_135_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 135)) % 1024 = 651 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 135 ≡ 651 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_136_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 136)) % 1024 = 929 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 136 ≡ 929 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_137_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 137)) % 1024 = 739 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 137 ≡ 739 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_138_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 138)) % 1024 = 169 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 138 ≡ 169 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_139_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 139)) % 1024 = 507 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 139 ≡ 507 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_140_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 140)) % 1024 = 497 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 140 ≡ 497 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_141_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 141)) % 1024 = 467 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 141 ≡ 467 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_142_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 142)) % 1024 = 377 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 142 ≡ 377 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_143_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 143)) % 1024 = 107 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 143 ≡ 107 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_144_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 144)) % 1024 = 321 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 144 ≡ 321 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_145_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 145)) % 1024 = 963 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 145 ≡ 963 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_146_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 146)) % 1024 = 841 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 146 ≡ 841 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_147_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 147)) % 1024 = 475 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 147 ≡ 475 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_148_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 148)) % 1024 = 401 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 148 ≡ 401 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_149_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 149)) % 1024 = 179 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 149 ≡ 179 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_150_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 150)) % 1024 = 537 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 150 ≡ 537 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_151_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 151)) % 1024 = 587 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 151 ≡ 587 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_152_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 152)) % 1024 = 737 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 152 ≡ 737 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_153_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 153)) % 1024 = 163 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 153 ≡ 163 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_154_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 154)) % 1024 = 489 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 154 ≡ 489 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_155_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 155)) % 1024 = 443 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 155 ≡ 443 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_156_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 156)) % 1024 = 305 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 156 ≡ 305 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_157_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 157)) % 1024 = 915 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 157 ≡ 915 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_158_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 158)) % 1024 = 697 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 158 ≡ 697 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_159_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 159)) % 1024 = 43 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 159 ≡ 43 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_160_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 160)) % 1024 = 129 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 160 ≡ 129 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_161_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 161)) % 1024 = 387 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 161 ≡ 387 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_162_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 162)) % 1024 = 137 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 162 ≡ 137 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_163_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 163)) % 1024 = 411 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 163 ≡ 411 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_164_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 164)) % 1024 = 209 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 164 ≡ 209 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_165_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 165)) % 1024 = 627 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 165 ≡ 627 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_166_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 166)) % 1024 = 857 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 166 ≡ 857 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_167_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 167)) % 1024 = 523 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 167 ≡ 523 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_168_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 168)) % 1024 = 545 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 168 ≡ 545 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_169_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 169)) % 1024 = 611 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 169 ≡ 611 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_170_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 170)) % 1024 = 809 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 170 ≡ 809 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_171_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 171)) % 1024 = 379 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 171 ≡ 379 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_172_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 172)) % 1024 = 113 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 172 ≡ 113 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_173_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 173)) % 1024 = 339 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 173 ≡ 339 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_174_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 174)) % 1024 = 1017 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 174 ≡ 1017 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_175_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 175)) % 1024 = 1003 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 175 ≡ 1003 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_176_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 176)) % 1024 = 961 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 176 ≡ 961 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_177_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 177)) % 1024 = 835 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 177 ≡ 835 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_178_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 178)) % 1024 = 457 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 178 ≡ 457 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_179_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 179)) % 1024 = 347 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 179 ≡ 347 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_180_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 180)) % 1024 = 17 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 180 ≡ 17 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_181_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 181)) % 1024 = 51 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 181 ≡ 51 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_182_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 182)) % 1024 = 153 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 182 ≡ 153 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_183_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 183)) % 1024 = 459 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 183 ≡ 459 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_184_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 184)) % 1024 = 353 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 184 ≡ 353 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_185_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 185)) % 1024 = 35 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 185 ≡ 35 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_186_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 186)) % 1024 = 105 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 186 ≡ 105 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_187_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 187)) % 1024 = 315 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 187 ≡ 315 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_188_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 188)) % 1024 = 945 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 188 ≡ 945 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_189_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 189)) % 1024 = 787 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 189 ≡ 787 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_190_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 190)) % 1024 = 313 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 190 ≡ 313 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

theorem pow_three_two_hundred_fifty_six_mul_add_191_mod_one_thousand_twenty_four (m : ℕ) :
    (3 ^ (256 * m + 191)) % 1024 = 939 := by
  have h1 : 3 ^ (256 * m) ≡ 1 [MOD 1024] := by
    have hb := Collatz.Community.Ledger.HPeelPowMod1024A.pow_three_two_hundred_fifty_six_mul_mod_one_thousand_twenty_four m
    simpa [Nat.ModEq] using hb
  have h2 : 3 ^ 191 ≡ 939 [MOD 1024] := by decide
  have h3 := h1.mul h2
  rw [← pow_add] at h3
  simpa [Nat.ModEq] using h3

end Collatz.Community.Ledger.HPeelPowMod1024C
