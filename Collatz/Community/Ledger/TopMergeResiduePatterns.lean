import Mathlib
import Collatz.Community.Ledger.TopMergeResidue

/-!
[lean-h] Next-stage draft (do-not-submit until TopMergeResidue lands):
11 pattern class theorems: equation 2^s*bd+1=3^r, r = r0 (mod 4096)
(r0 exact-verified unique with 3^r0 = 2^s*c+1 mod 2^14), r>=b imply
both den divisibilities, via three_pow_modEq_of_modEq_4096 +
residue_source + TopMergeCRT.pattern_i_full. mu/Gamma NOT
Lean-established.
-/

set_option exponentiation.threshold 8192

namespace CollatzConjecture.TopMergeResiduePatterns

theorem pattern_0_class {bd r : ℕ} (h : 2 ^ 4 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 444 [MOD 4096]) (hr : 2 ≤ r) :
    1728 ∣ 3189 * bd + 201 ∧ 432 ∣ 3189 * bd + 201 := by
  have hc : 3 ^ r ≡ 2 ^ 4 * 59 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 444 ≡ 2 ^ 4 * 59 + 1 [MOD 2 ^ 14] := by norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergeCRT.pattern_0_full
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc) h hr

theorem pattern_1_class {bd r : ℕ} (h : 2 ^ 4 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 3132 [MOD 4096]) (hr : 3 ≤ r) :
    31104 ∣ 33309 * bd + 2097 ∧ 7776 ∣ 33309 * bd + 2097 := by
  have hc : 3 ^ r ≡ 2 ^ 4 * 2651 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 3132 ≡ 2 ^ 4 * 2651 + 1 [MOD 2 ^ 14] := by norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergeCRT.pattern_1_full
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc) h hr

theorem pattern_2_class {bd r : ℕ} (h : 2 ^ 5 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 3512 [MOD 4096]) (hr : 2 ≤ r) :
    432 ∣ 1797 * bd + 57 ∧ 108 ∣ 1797 * bd + 57 := by
  have hc : 3 ^ r ≡ 2 ^ 5 * 43 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 3512 ≡ 2 ^ 5 * 43 + 1 [MOD 2 ^ 14] := by norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergeCRT.pattern_2_full
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc) h hr

theorem pattern_3_class {bd r : ℕ} (h : 2 ^ 5 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 3832 [MOD 4096]) (hr : 3 ≤ r) :
    7776 ∣ 18477 * bd + 585 ∧ 1944 ∣ 18477 * bd + 585 := by
  have hc : 3 ^ r ≡ 2 ^ 5 * 691 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 3832 ≡ 2 ^ 5 * 691 + 1 [MOD 2 ^ 14] := by norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergeCRT.pattern_3_full
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc) h hr

theorem pattern_4_class {bd r : ℕ} (h : 2 ^ 5 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 3672 [MOD 4096]) (hr : 3 ≤ r) :
    15552 ∣ 24237 * bd + 765 ∧ 3888 ∣ 24237 * bd + 765 := by
  have hc : 3 ^ r ≡ 2 ^ 5 * 367 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 3672 ≡ 2 ^ 5 * 367 + 1 [MOD 2 ^ 14] := by norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergeCRT.pattern_4_full
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc) h hr

theorem pattern_5_class {bd r : ℕ} (h : 2 ^ 5 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 376 [MOD 4096]) (hr : 4 ≤ r) :
    139968 ∣ 180117 * bd + 5697 ∧ 34992 ∣ 180117 * bd + 5697 := by
  have hc : 3 ^ r ≡ 2 ^ 5 * 1987 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 376 ≡ 2 ^ 5 * 1987 + 1 [MOD 2 ^ 14] := by norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergeCRT.pattern_5_full
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc) h hr

theorem pattern_6_class {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 1008 [MOD 4096]) (hr : 2 ≤ r) :
    108 ∣ 1317 * bd + 21 ∧ 27 ∣ 1317 * bd + 21 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 35 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 1008 ≡ 2 ^ 6 * 35 + 1 [MOD 2 ^ 14] := by norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergeCRT.pattern_6_full
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc) h hr

theorem pattern_7_class {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 2192 [MOD 4096]) (hr : 3 ≤ r) :
    1944 ∣ 13005 * bd + 207 ∧ 486 ∣ 13005 * bd + 207 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 197 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 2192 ≡ 2 ^ 6 * 197 + 1 [MOD 2 ^ 14] := by norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergeCRT.pattern_7_full
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc) h hr

theorem pattern_8_class {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 2256 [MOD 4096]) (hr : 4 ≤ r) :
    34992 ∣ 123957 * bd + 1971 ∧ 8748 ∣ 123957 * bd + 1971 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 953 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 2256 ≡ 2 ^ 6 * 953 + 1 [MOD 2 ^ 14] := by norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergeCRT.pattern_8_full
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc) h hr

theorem pattern_9_class {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 80 [MOD 4096]) (hr : 5 ≤ r) :
    629856 ∣ 1157085 * bd + 18387 ∧ 157464 ∣ 1157085 * bd + 18387 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 2897 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 80 ≡ 2 ^ 6 * 2897 + 1 [MOD 2 ^ 14] := by norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergeCRT.pattern_9_full
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc) h hr

theorem pattern_10_class {bd r : ℕ} (h : 2 ^ 7 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 2720 [MOD 4096]) (hr : 1 ≤ r) :
    3 ∣ 125 * bd + 1 ∧ 3 ∣ 125 * bd + 1 := by
  have hc : 3 ^ r ≡ 2 ^ 7 * 1 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 2720 ≡ 2 ^ 7 * 1 + 1 [MOD 2 ^ 14] := by norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergeCRT.pattern_10_full
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc) h hr

end CollatzConjecture.TopMergeResiduePatterns
