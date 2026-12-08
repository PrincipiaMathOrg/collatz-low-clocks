import Mathlib

/-!
# Exact arithmetic for the successor-dependent cycle frontier

Two kernel-checked integer inequalities turn the successor multiplier bound
into the fixed lower bound 3631 on the number of odd steps.
-/

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 10000

namespace CollatzConjecture.SuccessorPacking

private theorem binary_power_eq (k a : ℕ) : npowBinRec k a = a ^ k := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

theorem lower_certificate : (2 : ℕ) ^ 1054 < 3 ^ 665 := by
  have h : npowBinRec 1054 (2 : ℕ) < npowBinRec 665 (3 : ℕ) := by decide +kernel
  simpa only [binary_power_eq] using h

theorem successor_certificate :
    (9000005 : ℕ) ^ 2966 < 1000000 ^ 2966 * 4 ^ 4701 := by
  have h : npowBinRec 2966 (9000005 : ℕ) <
      npowBinRec 2966 (1000000 : ℕ) * npowBinRec 4701 (4 : ℕ) := by decide +kernel
  simpa only [binary_power_eq] using h

theorem lower_slope {k s : ℕ} (hk : 0 < k) (hd : (3 : ℕ) ^ k < 2 ^ s) :
    1054 * k < 665 * s := by
  have h₁ : (2 : ℕ) ^ (1054 * k) < 3 ^ (665 * k) := by
    simpa only [← pow_mul] using
      Nat.pow_lt_pow_left lower_certificate (Nat.ne_of_gt hk)
  have h₂ : (3 : ℕ) ^ (665 * k) < 2 ^ (s * 665) := by
    simpa only [← pow_mul, Nat.mul_comm k 665] using
      Nat.pow_lt_pow_left hd (by decide : 665 ≠ 0)
  have hpow : (2 : ℕ) ^ (1054 * k) < 2 ^ (s * 665) := by
    exact h₁.trans h₂
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  simpa only [Nat.mul_comm s 665] using hlt

theorem successor_slope {k s : ℕ} (hk : 0 < k)
    (hb : (1000000 : ℕ) ^ k * 2 ^ (2 * s) ≤ 9000005 ^ k) :
    2966 * s < 4701 * k := by
  have hb' : (1000000 : ℕ) ^ k * 4 ^ s ≤ 9000005 ^ k := by
    simpa only [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide] using hb
  by_contra! hge
  have h₁ := Nat.pow_lt_pow_left successor_certificate (Nat.ne_of_gt hk)
  have h₂ : ((1000000 : ℕ) ^ 2966 * 4 ^ 4701) ^ k ≤
      (1000000 ^ k * 4 ^ s) ^ 2966 := by
    simp only [mul_pow, ← pow_mul]
    rw [Nat.mul_comm 2966 k]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have h₃ := Nat.pow_le_pow_left hb' 2966
  have hbad := h₁.trans_le (h₂.trans h₃)
  simp only [← pow_mul, Nat.mul_comm 2966 k] at hbad
  exact (Nat.lt_irrefl _) hbad

theorem length_ge_3631_of_successor_bound {k s : ℕ}
    (hk : 0 < k) (hd : (3 : ℕ) ^ k < 2 ^ s)
    (hb : (1000000 : ℕ) ^ k * 2 ^ (2 * s) ≤ 9000005 ^ k) : 3631 ≤ k := by
  have hlo := lower_slope hk hd
  have hhi := successor_slope hk hb
  omega

#print axioms lower_certificate
#print axioms successor_certificate
#print axioms lower_slope
#print axioms successor_slope
#print axioms length_ge_3631_of_successor_bound

end CollatzConjecture.SuccessorPacking
