import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Pow

/-!
Spike suffix Q >= 30 exact rational lemma (lean-2e1c09507f22).
Abstract rational core only; identification with spike/suffix
quantities and both callbacks remain explicit unproved links.
-/

namespace SpikeSuffixQ30

theorem q_ge_30 {D Q : ℕ} (hD : 1 ≤ D)
    (h : (2 : ℚ) ^ D * (2 / 3) ^ Q ≤ 11906 / (10000 * 80000)) :
    30 ≤ Q := by
  by_contra hlt
  push_neg at hlt
  have hQ : Q ≤ 29 := by omega
  have hsplit : (2 / 3 : ℚ) ^ 29 = (2 / 3) ^ Q * (2 / 3) ^ (29 - Q) := by
    rw [← pow_add]; congr 1; omega
  have hle1 : (2 / 3 : ℚ) ^ (29 - Q) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hpow : (2 / 3 : ℚ) ^ 29 ≤ (2 / 3) ^ Q := by
    rw [hsplit]
    exact mul_le_of_le_one_right (by positivity) hle1
  have hD2 : (2 : ℚ) ≤ 2 ^ D := by
    calc (2 : ℚ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hD
  have hge : (2 : ℚ) * (2 / 3) ^ 29 ≤ 2 ^ D * (2 / 3) ^ Q :=
    mul_le_mul hD2 hpow (by positivity) (by positivity)
  norm_num at hge
  linarith

#print axioms q_ge_30

end SpikeSuffixQ30
