import Mathlib
import Collatz.Community.Ledger.TopMergeV2Nat

/-!
[lean-h] Next-stage draft (do-not-submit until TopMergeV2Nat lands):
pattern v2 instantiations. For 10 of 11 patterns v2(A*c+B) = v < T =
14-s exact-verified, so bd = c (mod 2^T) forces exact valuation v of
A*bd+B. PATTERN 8 EXCLUDED: v2 = 8 = T, valuation NOT forced by
mod 2^8 alone (perturbation can cancel); needs stronger residue.
mu/Gamma NOT Lean-established.
-/

namespace CollatzConjecture.TopMergePatternV2

theorem pattern_0_v2 {bd : ℕ} (hcong : bd ≡ 59 [MOD 2 ^ 10]) :
    2 ^ 6 ∣ 3189 * bd + 201 ∧ ¬ 2 ^ (6 + 1) ∣ 3189 * bd + 201 :=
  CollatzConjecture.TopMergeV2Nat.exact_pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num) (by norm_num)

theorem pattern_1_v2 {bd : ℕ} (hcong : bd ≡ 2651 [MOD 2 ^ 10]) :
    2 ^ 7 ∣ 33309 * bd + 2097 ∧ ¬ 2 ^ (7 + 1) ∣ 33309 * bd + 2097 :=
  CollatzConjecture.TopMergeV2Nat.exact_pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num) (by norm_num)

theorem pattern_2_v2 {bd : ℕ} (hcong : bd ≡ 43 [MOD 2 ^ 9]) :
    2 ^ 4 ∣ 1797 * bd + 57 ∧ ¬ 2 ^ (4 + 1) ∣ 1797 * bd + 57 :=
  CollatzConjecture.TopMergeV2Nat.exact_pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num) (by norm_num)

theorem pattern_3_v2 {bd : ℕ} (hcong : bd ≡ 691 [MOD 2 ^ 9]) :
    2 ^ 6 ∣ 18477 * bd + 585 ∧ ¬ 2 ^ (6 + 1) ∣ 18477 * bd + 585 :=
  CollatzConjecture.TopMergeV2Nat.exact_pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num) (by norm_num)

theorem pattern_4_v2 {bd : ℕ} (hcong : bd ≡ 367 [MOD 2 ^ 9]) :
    2 ^ 8 ∣ 24237 * bd + 765 ∧ ¬ 2 ^ (8 + 1) ∣ 24237 * bd + 765 :=
  CollatzConjecture.TopMergeV2Nat.exact_pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num) (by norm_num)

theorem pattern_5_v2 {bd : ℕ} (hcong : bd ≡ 1987 [MOD 2 ^ 9]) :
    2 ^ 6 ∣ 180117 * bd + 5697 ∧ ¬ 2 ^ (6 + 1) ∣ 180117 * bd + 5697 :=
  CollatzConjecture.TopMergeV2Nat.exact_pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num) (by norm_num)

theorem pattern_6_v2 {bd : ℕ} (hcong : bd ≡ 35 [MOD 2 ^ 8]) :
    2 ^ 2 ∣ 1317 * bd + 21 ∧ ¬ 2 ^ (2 + 1) ∣ 1317 * bd + 21 :=
  CollatzConjecture.TopMergeV2Nat.exact_pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num) (by norm_num)

theorem pattern_7_v2 {bd : ℕ} (hcong : bd ≡ 197 [MOD 2 ^ 8]) :
    2 ^ 4 ∣ 13005 * bd + 207 ∧ ¬ 2 ^ (4 + 1) ∣ 13005 * bd + 207 :=
  CollatzConjecture.TopMergeV2Nat.exact_pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num) (by norm_num)

theorem pattern_9_v2 {bd : ℕ} (hcong : bd ≡ 2897 [MOD 2 ^ 8]) :
    2 ^ 6 ∣ 1157085 * bd + 18387 ∧ ¬ 2 ^ (6 + 1) ∣ 1157085 * bd + 18387 :=
  CollatzConjecture.TopMergeV2Nat.exact_pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num) (by norm_num)

theorem pattern_10_v2 {bd : ℕ} (hcong : bd ≡ 1 [MOD 2 ^ 7]) :
    2 ^ 1 ∣ 125 * bd + 1 ∧ ¬ 2 ^ (1 + 1) ∣ 125 * bd + 1 :=
  CollatzConjecture.TopMergeV2Nat.exact_pow_two_dvd_of_modEq hcong
    (by norm_num) (by norm_num) (by norm_num)

end CollatzConjecture.TopMergePatternV2
