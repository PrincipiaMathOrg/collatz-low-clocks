import Mathlib
import Collatz.Community.Ledger.VarlenGamma

/- Variable-length lookahead block, slope form (lean-f60de97913eb stage 2
prep, source n-b6d4159c15). Converts VarlenGamma.contraction_exponent_ge
into the multiplicative slope bound 3^A / 2^S <= 2^(-(S/1.62 + 1/20)).
Word existence per residue class, extraction, and lifting remain
explicit hypotheses / open stages; nothing about actual block words
is proved here. -/

namespace VarlenSlope

theorem slope_le_rpow {A S : ℕ}
    (hS8 : 8 <= S) (hS25 : S <= 25) (h : 4 * A + 1 <= S) :
    (3 : ℝ) ^ A / 2 ^ S <= (2 : ℝ) ^ (-((S : ℝ) / (162 / 100) + 1 / 20)) := by
  have hexp := VarlenGamma.contraction_exponent_ge hS8 hS25 h
  have h3 : (3 : ℝ) ^ A = (2 : ℝ) ^ ((A : ℝ) * Real.logb 2 3) := by
    calc (3 : ℝ) ^ A = ((2 : ℝ) ^ (Real.logb 2 3)) ^ A := by
          rw [Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1)
            (by norm_num : (0:ℝ) < 3)]
      _ = (2 : ℝ) ^ ((A : ℝ) * Real.logb 2 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) <= 2)]
          congr 1
          ring
  have h2 : (2 : ℝ) ^ S = (2 : ℝ) ^ ((S : ℝ)) := by
    rw [Real.rpow_natCast]
  rw [h3, h2, ← Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [hexp]

theorem slope_le_sixteenth {A S : ℕ}
    (hS8 : 8 <= S) (hS25 : S <= 25) (h : 4 * A + 1 <= S) :
    (3 : ℝ) ^ A / 2 ^ S <= 1 / 16 := by
  have h1 := slope_le_rpow hS8 hS25 h
  have hS : (8 : ℝ) <= S := by exact_mod_cast hS8
  have h2 : (2 : ℝ) ^ (-((S : ℝ) / (162 / 100) + 1 / 20)) <= (2 : ℝ) ^ (-4 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have h3 : (2 : ℝ) ^ (-4 : ℝ) = 1 / 16 := by
    rw [show (-4 : ℝ) = (-4 : ℤ) by norm_num, Real.rpow_intCast]
    norm_num
  linarith [h1, h2.trans_eq h3]

theorem slope_pos {A S : ℕ} : 0 < (3 : ℝ) ^ A / 2 ^ S := by positivity


end VarlenSlope
