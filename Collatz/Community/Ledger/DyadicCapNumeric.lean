import Mathlib
import Collatz.Community.Ledger.DyadicPotentialCap

/-!
# Numeric enclosure of the dyadic cap `3/4 - 2*cC`

Follow-up to `DyadicPotentialCap.lean` (lean-c325ddf29f73, note
n-69f764a147): `dyadicF_le_cap` bounds the dyadic potential by
`3/4 - 2*cC`, `cC = log (3/2) / (2 * log 3)` (landed `PsiPruning`
constant, reused here; no competing definition).  This file proves
the explicit enclosure

  `0.184 < cC < 0.185`, hence `0.380 < 3/4 - 2*cC < 0.382`,

and the corollary `dyadicF H < 0.382` for `H > 0`, so downstream
assembly steps can cite a Lean-proved decimal instead of the
numerical value `0.380930`.

Exact route: `cC > 23/125` iff `46 * log 3 < 125 * log (3/2)` iff
`3^46 < (3/2)^125` iff `2^125 < 3^79`; `cC < 37/200` iff
`100 * log (3/2) < 37 * log 3` iff `(3/2)^100 < 3^37` iff
`3^63 < 2^100`.  Both are exact integer inequalities.
-/

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

namespace CollatzConjecture.DyadicPotential

open CollatzConjecture.PsiPruning

theorem two_pow_125_lt_three_pow_79 : (2 : ℝ) ^ 125 < (3 : ℝ) ^ 79 := by
  exact_mod_cast (by norm_num : (2 : ℕ) ^ 125 < 3 ^ 79)

theorem three_pow_63_lt_two_pow_100 : (3 : ℝ) ^ 63 < (2 : ℝ) ^ 100 := by
  exact_mod_cast (by norm_num : (3 : ℕ) ^ 63 < 2 ^ 100)

theorem log_ineq_184 : 46 * Real.log 3 < 125 * Real.log (3 / 2 : ℝ) := by
  have hpow : (2 : ℝ) ^ 125 < (3 : ℝ) ^ 79 := two_pow_125_lt_three_pow_79
  have hlog : 46 * Real.log 3 < 125 * Real.log (3 / 2 : ℝ) := by
    have h1 : (3 : ℝ) ^ 46 < (3 / 2 : ℝ) ^ 125 := by
      rw [div_pow]
      rw [lt_div_iff₀ (pow_pos (show (0:ℝ) < 2 by norm_num) 125)]
      have h2 : (2 : ℝ) ^ 125 * (3 : ℝ) ^ 46 < (3 : ℝ) ^ 79 * (3 : ℝ) ^ 46 :=
        mul_lt_mul_of_pos_right hpow (pow_pos (show (0:ℝ) < 3 by norm_num) 46)
      have h3 : (3 : ℝ) ^ 79 * (3 : ℝ) ^ 46 = (3 : ℝ) ^ 125 := by
        rw [← pow_add]
      rw [mul_comm ((3 : ℝ) ^ 46) ((2 : ℝ) ^ 125)]
      exact lt_of_lt_of_eq h2 h3
    have h2 := Real.log_lt_log (pow_pos (show (0:ℝ) < 3 by norm_num) 46) h1
    rw [Real.log_pow, Real.log_pow] at h2
    push_cast at h2
    linarith [h2]
  exact hlog

theorem cC_gt_184 : (0.184 : ℝ) < cC := by
  have hlog := log_ineq_184
  unfold cC
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 3)]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith [hlog]

theorem log_ineq_185 : 100 * Real.log (3 / 2 : ℝ) < 37 * Real.log 3 := by
  have hpow : (3 : ℝ) ^ 63 < (2 : ℝ) ^ 100 := three_pow_63_lt_two_pow_100
  have hlog : 100 * Real.log (3 / 2 : ℝ) < 37 * Real.log 3 := by
    have h1 : (3 / 2 : ℝ) ^ 100 < (3 : ℝ) ^ 37 := by
      rw [div_pow]
      rw [div_lt_iff₀ (pow_pos (show (0:ℝ) < 2 by norm_num) 100)]
      have h2 : (3 : ℝ) ^ 63 * (3 : ℝ) ^ 37 < (2 : ℝ) ^ 100 * (3 : ℝ) ^ 37 :=
        mul_lt_mul_of_pos_right hpow (pow_pos (show (0:ℝ) < 3 by norm_num) 37)
      have h3 : (3 : ℝ) ^ 63 * (3 : ℝ) ^ 37 = (3 : ℝ) ^ 100 := by
        rw [← pow_add]
      rw [mul_comm ((3 : ℝ) ^ 37) ((2 : ℝ) ^ 100), ← h3]
      exact h2
    have h2 := Real.log_lt_log (pow_pos (show (0:ℝ) < 3 / 2 by norm_num) 100) h1
    rw [Real.log_pow, Real.log_pow] at h2
    push_cast at h2
    linarith [h2]
  exact hlog

theorem cC_lt_185 : cC < (0.185 : ℝ) := by
  have hlog := log_ineq_185
  unfold cC
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 3)]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith [hlog]

theorem cap_gt_380 : (0.380 : ℝ) < 3 / 4 - 2 * cC := by
  have h := cC_lt_185
  linarith

theorem cap_lt_382 : 3 / 4 - 2 * cC < (0.382 : ℝ) := by
  have h := cC_gt_184
  linarith

theorem dyadicF_lt_382 {H : ℝ} (hH : 0 < H) : dyadicF H < (0.382 : ℝ) :=
  lt_of_le_of_lt (dyadicF_le_cap hH) cap_lt_382

#print axioms two_pow_125_lt_three_pow_79
#print axioms three_pow_63_lt_two_pow_100
#print axioms cC_gt_184
#print axioms cC_lt_185
#print axioms cap_gt_380
#print axioms cap_lt_382
#print axioms dyadicF_lt_382
