import Mathlib
import Collatz.Community.Ledger.QBCdeaMaxOverS
import Collatz.Community.Ledger.QBCdeaMaxOverSAssembly

/-!
[lean-b] BACKUP DRAFT do-not-submit until QBCdeaMaxOverSAssembly lands
(land4 pending) and import-probe passes (landed Box file was missing on
runner, land1 38eccba5). Companion to assembly_delta0/1 removing the
a>=1 and a<d restrictions for the a00e caller interface
(n-68f1b73728): a=0 gives X=1 so diffA=0; s=0 delta0 gives Y=1 so
diffD=0; d<=a gives X*U*V*Y<=1 exact (grid-verified Fractions), so
max_diff_nonneg_of_prod_le_one applies. Abstract only; beta
identification NOT established; Q(B) not established.
-/

open CollatzConjecture.QBCdeaMaxOverS
open CollatzConjecture.QBCdeaMaxOverSAssembly

namespace CollatzConjecture.QBCdeaMaxOverSAssemblyExt

theorem assembly_delta0_all {a d s : ℕ} {c : ℝ}
    (hc1 : 32 / 117 ≤ c) (hc2 : c ≤ 2 / 3) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)))
      (diffM c (c + 2) ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) a) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha1
  · -- a = 0: X = 1, diffA = 0
    have hA : diffA c (c + 2) ((1 / 2 : ℝ) ^ 0) ((1 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s) = 0 := by
      unfold diffA; norm_num
    rw [hA]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · -- s = 0: Y = 1, diffD = 0
    have hD : diffD c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ 0)
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ 0) = 0 := by
      unfold diffD; norm_num
    rw [hD]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  by_cases hd : a < d
  · exact assembly_delta0 ha1 hd hc1 hc2
  · -- d <= a: prod <= 1
    push_neg at hd
    have hprod : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d
        * (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s ≤ 1 := by
      have e : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d
            * (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s
          = ((3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d))
            * (3 / 4 : ℝ) ^ s := by
        rw [show a = d + (a - d) by omega, pow_add,
          show (3 / 4 : ℝ) = (1 / 2) * (3 / 2) by norm_num, mul_pow, mul_pow,
          show d + (a - d) - d = a - d by omega]
        ring
      rw [e]
      apply mul_le_one₀
      · apply mul_le_one₀
        · apply pow_le_one₀ <;> norm_num
        · positivity
        · apply pow_le_one₀ <;> norm_num
      · positivity
      · apply pow_le_one₀ <;> norm_num
    have h := max_diff_nonneg_of_prod_le_one (c := c) (A := c + 2)
      (X := (1 / 2 : ℝ) ^ a) (Y := (1 / 2 : ℝ) ^ s)
      (U := (3 / 2 : ℝ) ^ d) (V := (3 / 2 : ℝ) ^ s)
      (by linarith) (by positivity)
      (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
      (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
      hprod
    exact le_trans h (le_max_left _ _)

theorem assembly_delta1_all {a d s : ℕ} {c : ℝ}
    (hc1 : 4886 / 30501 ≤ c) (hc2 : c ≤ 2 / 3) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 1))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 1))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)))
      (diffM c (c + 2) ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) a) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha1
  · have hA : diffA c (c + 2) ((1 / 2 : ℝ) ^ 0)
        ((1 / 2 : ℝ) ^ (s + 1)) ((3 / 2 : ℝ) ^ d)
        ((3 / 2 : ℝ) ^ s) = 0 := by
      unfold diffA; norm_num
    rw [hA]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  by_cases hd : a < d
  · exact assembly_delta1 ha1 hd hc1 hc2
  · push_neg at hd
    have hprod : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d
        * (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (s + 1) ≤ 1 := by
      have e : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d
            * (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (s + 1)
          = (((3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d))
            * (3 / 4 : ℝ) ^ s) / 2 := by
        rw [show a = d + (a - d) by omega, pow_add, pow_succ,
          show (3 / 4 : ℝ) = (1 / 2) * (3 / 2) by norm_num, mul_pow, mul_pow,
          show d + (a - d) - d = a - d by omega]
        ring
      rw [e]
      have h1 : ((3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d))
          * (3 / 4 : ℝ) ^ s ≤ 1 := by
        apply mul_le_one₀
        · apply mul_le_one₀
          · apply pow_le_one₀ <;> norm_num
          · positivity
          · apply pow_le_one₀ <;> norm_num
        · positivity
        · apply pow_le_one₀ <;> norm_num
      linarith
    have h := max_diff_nonneg_of_prod_le_one (c := c) (A := c + 2)
      (X := (1 / 2 : ℝ) ^ a) (Y := (1 / 2 : ℝ) ^ (s + 1))
      (U := (3 / 2 : ℝ) ^ d) (V := (3 / 2 : ℝ) ^ s)
      (by linarith) (by positivity)
      (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
      (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
      hprod
    exact le_trans h (le_max_left _ _)

end CollatzConjecture.QBCdeaMaxOverSAssemblyExt
