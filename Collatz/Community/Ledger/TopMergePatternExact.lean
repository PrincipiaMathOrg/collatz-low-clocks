import Mathlib
import Collatz.Community.Ledger.TopMergeResiduePatterns
import Collatz.Community.Ledger.TopMergePatternV2

/-!
[lean-h] Next-stage draft (do-not-submit until TopMergePatternV2 lands): consumer assembly. Equation 2^s*bd+1 = 3^r plus r-class
(r mod 4096; pattern8 handled in TopMergePattern8Split) gives the EXACT 2-adic
valuation of each pattern numerator A*bd+B, combining
TopMergeResidue.residue_source with TopMergePatternV2.pattern_i_v2
(pattern8 via TopMergePattern8Split). All constants exact-verified.
mu/Gamma NOT Lean-established.
-/

set_option exponentiation.threshold 8192

namespace CollatzConjecture.TopMergePatternExact

/-- Pattern0: equation + r-class force exact valuation 6. -/
theorem pattern_0_exact {bd r : ℕ} (h : 2 ^ 4 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 444 [MOD 4096]) :
    2 ^ 6 ∣ 3189 * bd + 201 ∧
      ¬ 2 ^ (6 + 1) ∣ 3189 * bd + 201 := by
  have hc : 3 ^ r ≡ 2 ^ 4 * 59 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 444 ≡ 2 ^ 4 * 59 + 1 [MOD 2 ^ 14] := by
      norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergePatternV2.pattern_0_v2
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc)

/-- Pattern1: equation + r-class force exact valuation 7. -/
theorem pattern_1_exact {bd r : ℕ} (h : 2 ^ 4 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 3132 [MOD 4096]) :
    2 ^ 7 ∣ 33309 * bd + 2097 ∧
      ¬ 2 ^ (7 + 1) ∣ 33309 * bd + 2097 := by
  have hc : 3 ^ r ≡ 2 ^ 4 * 2651 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 3132 ≡ 2 ^ 4 * 2651 + 1 [MOD 2 ^ 14] := by
      norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergePatternV2.pattern_1_v2
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc)

/-- Pattern2: equation + r-class force exact valuation 4. -/
theorem pattern_2_exact {bd r : ℕ} (h : 2 ^ 5 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 3512 [MOD 4096]) :
    2 ^ 4 ∣ 1797 * bd + 57 ∧
      ¬ 2 ^ (4 + 1) ∣ 1797 * bd + 57 := by
  have hc : 3 ^ r ≡ 2 ^ 5 * 43 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 3512 ≡ 2 ^ 5 * 43 + 1 [MOD 2 ^ 14] := by
      norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergePatternV2.pattern_2_v2
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc)

/-- Pattern3: equation + r-class force exact valuation 6. -/
theorem pattern_3_exact {bd r : ℕ} (h : 2 ^ 5 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 3832 [MOD 4096]) :
    2 ^ 6 ∣ 18477 * bd + 585 ∧
      ¬ 2 ^ (6 + 1) ∣ 18477 * bd + 585 := by
  have hc : 3 ^ r ≡ 2 ^ 5 * 691 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 3832 ≡ 2 ^ 5 * 691 + 1 [MOD 2 ^ 14] := by
      norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergePatternV2.pattern_3_v2
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc)

/-- Pattern4: equation + r-class force exact valuation 8. -/
theorem pattern_4_exact {bd r : ℕ} (h : 2 ^ 5 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 3672 [MOD 4096]) :
    2 ^ 8 ∣ 24237 * bd + 765 ∧
      ¬ 2 ^ (8 + 1) ∣ 24237 * bd + 765 := by
  have hc : 3 ^ r ≡ 2 ^ 5 * 367 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 3672 ≡ 2 ^ 5 * 367 + 1 [MOD 2 ^ 14] := by
      norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergePatternV2.pattern_4_v2
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc)

/-- Pattern5: equation + r-class force exact valuation 6. -/
theorem pattern_5_exact {bd r : ℕ} (h : 2 ^ 5 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 376 [MOD 4096]) :
    2 ^ 6 ∣ 180117 * bd + 5697 ∧
      ¬ 2 ^ (6 + 1) ∣ 180117 * bd + 5697 := by
  have hc : 3 ^ r ≡ 2 ^ 5 * 1987 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 376 ≡ 2 ^ 5 * 1987 + 1 [MOD 2 ^ 14] := by
      norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergePatternV2.pattern_5_v2
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc)

/-- Pattern6: equation + r-class force exact valuation 2. -/
theorem pattern_6_exact {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 1008 [MOD 4096]) :
    2 ^ 2 ∣ 1317 * bd + 21 ∧
      ¬ 2 ^ (2 + 1) ∣ 1317 * bd + 21 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 35 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 1008 ≡ 2 ^ 6 * 35 + 1 [MOD 2 ^ 14] := by
      norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergePatternV2.pattern_6_v2
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc)

/-- Pattern7: equation + r-class force exact valuation 4. -/
theorem pattern_7_exact {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 2192 [MOD 4096]) :
    2 ^ 4 ∣ 13005 * bd + 207 ∧
      ¬ 2 ^ (4 + 1) ∣ 13005 * bd + 207 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 197 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 2192 ≡ 2 ^ 6 * 197 + 1 [MOD 2 ^ 14] := by
      norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergePatternV2.pattern_7_v2
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc)

/-- Pattern9: equation + r-class force exact valuation 6. -/
theorem pattern_9_exact {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 80 [MOD 4096]) :
    2 ^ 6 ∣ 1157085 * bd + 18387 ∧
      ¬ 2 ^ (6 + 1) ∣ 1157085 * bd + 18387 := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 2897 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 80 ≡ 2 ^ 6 * 2897 + 1 [MOD 2 ^ 14] := by
      norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergePatternV2.pattern_9_v2
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc)

/-- Pattern10: equation + r-class force exact valuation 1. -/
theorem pattern_10_exact {bd r : ℕ} (h : 2 ^ 7 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 2720 [MOD 4096]) :
    2 ^ 1 ∣ 125 * bd + 1 ∧
      ¬ 2 ^ (1 + 1) ∣ 125 * bd + 1 := by
  have hc : 3 ^ r ≡ 2 ^ 7 * 1 + 1 [MOD 2 ^ 14] := by
    have h1 := CollatzConjecture.TopMergeResidue.three_pow_modEq_of_modEq_4096 hr0
    have h2 : (3 : ℕ) ^ 2720 ≡ 2 ^ 7 * 1 + 1 [MOD 2 ^ 14] := by
      norm_num [Nat.ModEq]
    exact h1.trans h2
  exact CollatzConjecture.TopMergePatternV2.pattern_10_v2
    (CollatzConjecture.TopMergeResidue.residue_source (by norm_num) h hc)

end CollatzConjecture.TopMergePatternExact
