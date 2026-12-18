import Mathlib
import Collatz.Community.Ledger.DyadicPotentialCap

/-!
# Tighter numeric enclosure of the dyadic cap `3/4 - 2*cC`

Companion to `DyadicCapNumeric.lean` (lean-574eee6393a3):
`0.1845 < cC < 0.1846`, hence `0.3808 < 3/4 - 2*cC < 0.381`,
and `dyadicF H < 0.381`, `dyadicFplus H < 0.381` for `H > 0`
(via landed `dyadicF_le_cap` / `dyadicFplus_le_cap`).

Exact route via small blocks (land1 with `2^1000<3^631` /
`3^1577<2^2500` failed: exponentiation threshold 256 + maxRecDepth):
`2^84 < 3^53` gives `31 * log 3 < 84 * log (3/2)`, i.e.
`cC > 31/168 = 0.184523... > 0.1845`;
`3^147 < 2^233` gives `233 * log (3/2) < 86 * log 3`, i.e.
`cC < 43/233 = 0.184549... < 0.1846`.
Both exact integer inequalities, verified in Python.
-/

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

namespace CollatzConjecture.DyadicPotential

open CollatzConjecture.PsiPruning

theorem two_pow_84_lt_three_pow_53 : (2 : ℝ) ^ 84 < (3 : ℝ) ^ 53 := by
  exact_mod_cast (by norm_num : (2 : ℕ) ^ 84 < 3 ^ 53)

theorem log_ineq_1845 : 31 * Real.log 3 < 84 * Real.log (3 / 2 : ℝ) := by
  have hpow : (2 : ℝ) ^ 84 < (3 : ℝ) ^ 53 := two_pow_84_lt_three_pow_53
  have h1 : (3 : ℝ) ^ 31 < (3 / 2 : ℝ) ^ 84 := by
    rw [div_pow]
    rw [lt_div_iff₀ (pow_pos (show (0:ℝ) < 2 by norm_num) 84)]
    have h2 : (2 : ℝ) ^ 84 * (3 : ℝ) ^ 31 < (3 : ℝ) ^ 53 * (3 : ℝ) ^ 31 :=
      mul_lt_mul_of_pos_right hpow (pow_pos (show (0:ℝ) < 3 by norm_num) 31)
    have h3 : (3 : ℝ) ^ 53 * (3 : ℝ) ^ 31 = (3 : ℝ) ^ 84 := by
      rw [← pow_add]
    rw [mul_comm ((3 : ℝ) ^ 31) ((2 : ℝ) ^ 84)]
    exact lt_of_lt_of_eq h2 h3
  have h2 := Real.log_lt_log (pow_pos (show (0:ℝ) < 3 by norm_num) 31) h1
  rw [Real.log_pow, Real.log_pow] at h2
  push_cast at h2
  linarith [h2]

theorem cC_gt_1845 : (0.1845 : ℝ) < cC := by
  have hlog := log_ineq_1845
  unfold cC
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 3)]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith [hlog]

theorem three_pow_147_lt_two_pow_233 : (3 : ℝ) ^ 147 < (2 : ℝ) ^ 233 := by
  exact_mod_cast (by norm_num : (3 : ℕ) ^ 147 < 2 ^ 233)

theorem log_ineq_1846 : 233 * Real.log (3 / 2 : ℝ) < 86 * Real.log 3 := by
  have hpow : (3 : ℝ) ^ 147 < (2 : ℝ) ^ 233 := three_pow_147_lt_two_pow_233
  have h1 : (3 / 2 : ℝ) ^ 233 < (3 : ℝ) ^ 86 := by
    rw [div_pow]
    rw [div_lt_iff₀ (pow_pos (show (0:ℝ) < 2 by norm_num) 233)]
    have h2 : (3 : ℝ) ^ 147 * (3 : ℝ) ^ 86 < (2 : ℝ) ^ 233 * (3 : ℝ) ^ 86 :=
      mul_lt_mul_of_pos_right hpow (pow_pos (show (0:ℝ) < 3 by norm_num) 86)
    have h3 : (3 : ℝ) ^ 147 * (3 : ℝ) ^ 86 = (3 : ℝ) ^ 233 := by
      rw [← pow_add]
    rw [mul_comm ((3 : ℝ) ^ 86) ((2 : ℝ) ^ 233), ← h3]
    exact h2
  have h2 := Real.log_lt_log (pow_pos (show (0:ℝ) < 3 / 2 by norm_num) 233) h1
  rw [Real.log_pow, Real.log_pow] at h2
  push_cast at h2
  linarith [h2]

theorem cC_lt_1846 : cC < (0.1846 : ℝ) := by
  have hlog := log_ineq_1846
  unfold cC
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 3)]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith [hlog]

theorem cap_gt_3808 : (0.3808 : ℝ) < 3 / 4 - 2 * cC := by
  have h := cC_lt_1846
  linarith

theorem cap_lt_381 : 3 / 4 - 2 * cC < (0.381 : ℝ) := by
  have h := cC_gt_1845
  linarith

theorem dyadicF_lt_381 {H : ℝ} (hH : 0 < H) : dyadicF H < (0.381 : ℝ) :=
  lt_of_le_of_lt (dyadicF_le_cap hH) cap_lt_381

theorem dyadicFplus_lt_381 {H : ℝ} (hH : 0 < H) :
    dyadicFplus H < (0.381 : ℝ) :=
  lt_of_le_of_lt (dyadicFplus_le_cap hH) cap_lt_381

#print axioms two_pow_84_lt_three_pow_53
#print axioms three_pow_147_lt_two_pow_233
#print axioms cC_gt_1845
#print axioms cC_lt_1846
#print axioms cap_gt_3808
#print axioms cap_lt_381
#print axioms dyadicF_lt_381
#print axioms dyadicFplus_lt_381
