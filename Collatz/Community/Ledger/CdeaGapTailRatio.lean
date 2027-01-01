import Mathlib
import Collatz.Community.Ledger.CdeaGapProdFormula

/-! [lean-c] Stage4 for lean-febf58d527c2: DM-tail reduction to the
single ratio condition (c+2)*(3/2)^a <= c*(3/2)^d (a>=1).
Full delta=4..9 components NOT established. -/
namespace CollatzConjecture.CdeaGap

theorem gapM_nonneg_of_ratio {a d s : ℕ} {c : ℝ} (ha : 1 ≤ a)
    (hc : 0 < c)
    (hratio : (c + 2) * (3 / 2 : ℝ) ^ a ≤ c * (3 / 2) ^ d) :
    0 ≤ gapM ((1 / 2) ^ a) ((3 / 2) ^ d) ((3 / 2) ^ s) ((3 / 2) ^ a) c := by
  apply gapM_nonneg_of_tail hc
  have h1 : (1 / 2 : ℝ) ^ a ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ a ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
      _ = 1 / 2 := by norm_num
  have hP : (0 : ℝ) ≤ (3 / 2) ^ a := by positivity
  have hX : (0 : ℝ) ≤ (1 / 2) ^ a := by positivity
  have hU : (0 : ℝ) ≤ (3 / 2) ^ d := by positivity
  have step1 : (c + 2) * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)
      ≤ (c + 2) * (3 / 2) ^ a :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have step2 : c * (3 / 2 : ℝ) ^ d
      ≤ 2 * c * (1 - (1 / 2 : ℝ) ^ a) * (3 / 2) ^ d := by
    nlinarith [mul_nonneg (mul_nonneg (le_of_lt hc) hU)
      (show (0 : ℝ) ≤ 1 - 2 * (1 / 2) ^ a by linarith)]
  linarith [step1, hratio, step2]

end CollatzConjecture.CdeaGap
