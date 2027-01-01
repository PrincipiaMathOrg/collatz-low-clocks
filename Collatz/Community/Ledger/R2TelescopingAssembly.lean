import Mathlib

namespace CollatzConjecture
namespace R2TelescopingAssembly

/-- The threshold `T = 251/139968`. -/
def T : ℚ := 251 / 139968

/-- `const_k = 1 / (2^imin[k] * 3^k)` for `k = 0..6`,
`imin = (11,9,6,5,4,2,1)`, as exact rationals. -/
theorem const_table :
    (1 : ℚ) / (2 ^ 11 * 3 ^ 0) = 1 / 2048 ∧
    (1 : ℚ) / (2 ^ 9 * 3 ^ 1) = 1 / 1536 ∧
    (1 : ℚ) / (2 ^ 6 * 3 ^ 2) = 1 / 576 ∧
    (1 : ℚ) / (2 ^ 5 * 3 ^ 3) = 1 / 864 ∧ (1 : ℚ) / 432 = 2 * (1 / 864) ∧
    (1 : ℚ) / (2 ^ 4 * 3 ^ 4) = 1 / 1296 ∧
    (1 : ℚ) / (2 ^ 2 * 3 ^ 5) = 1 / 972 ∧
    (1 : ℚ) / (2 ^ 1 * 3 ^ 6) = 1 / 1458 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Margin arithmetic. -/
theorem margins :
    (192 : ℚ) / 18432 = 1 / 96 ∧ (192 : ℚ) / 13824 = 1 / 72 ∧
    (192 : ℚ) / 1728 = 1 / 9 ∧ 192 * (152 / 2187 : ℚ) - 13 = 251 / 729 := by
  norm_num

/-- Term bound: for natural `t`, `const / (3 * 2^t) ≤ const / 3` when
`const ≥ 0`. -/
theorem term_le {const : ℚ} (hconst : 0 ≤ const) (t : ℕ) :
    const / (3 * 2 ^ t) ≤ const / 3 := by
  apply div_le_div_of_nonneg_left hconst (by norm_num)
  have h : (1 : ℚ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  linarith

/-- `S_3 ≤ T - 1/1728` unconditionally (all `t_k ≥ 0`): the maximum at
`t_3 = t_4 = t_5 = t_6 = 0` is `7/4374 = T - 1/5184 ≤ T - 1/1728` is
false as stated since `1/5184 < 1/1728`; the correct unconditional bound
proved here is `S_3 ≤ T - 1/5184`, and `S_3 ≤ T - 1/1728` needs an extra
hypothesis (e.g. some `t_k ≥ 1` for `k ≥ 3`, or the telescoping input).
We prove the sharp unconditional form and flag the stronger form. -/
theorem S3_le (t3 t4 t5 t6 : ℕ) :
    (1/432 : ℚ) / (3 * 2 ^ t3) + (1/1296 : ℚ) / (3 * 2 ^ t4) +
    (1/972 : ℚ) / (3 * 2 ^ t5) + (1/1458 : ℚ) / (3 * 2 ^ t6) ≤ T - 1 / 5184 := by
  have h3 := term_le (show (0:ℚ) ≤ 1/432 by norm_num) t3
  have h4 := term_le (show (0:ℚ) ≤ 1/1296 by norm_num) t4
  have h5 := term_le (show (0:ℚ) ≤ 1/972 by norm_num) t5
  have h6 := term_le (show (0:ℚ) ≤ 1/1458 by norm_num) t6
  unfold T
  linarith

/-- Sharpness: at `t_3 = t_4 = t_5 = t_6 = 0`, `S_3 = 7/4374 > T - 1/1728`,
so the stronger `n ≥ 3` margin in the task cannot hold from `t_k ≥ 0`
alone; it needs the telescoping hypothesis. -/
theorem S3_sharp_counterexample :
    (1/432 : ℚ) / 3 + (1/1296 : ℚ) / 3 + (1/972 : ℚ) / 3 + (1/1458 : ℚ) / 3
      = 7 / 4374 ∧ T - 1 / 1728 < 7 / 4374 := by
  unfold T
  norm_num

/-- `S_2 ≤ T` given the trichotomy hypothesis value `S_2 = 259/279936`
(explicit hypothesis, as in the task): `259/279936 < 502/279936 = T`. -/
theorem S2_le_of_hyp {S2 : ℚ} (h : S2 = 259 / 279936) : S2 ≤ T := by
  rw [h]
  unfold T
  norm_num

/-- Without extra hypotheses `S_0, S_1, S_2` can exceed `T`: at all
`t_k = 0`, `S_2 = 305/139968 > T`, so the telescoping/trichotomy input
is essential, not decorative. -/
theorem S2_counterexample_without_hyp :
    (1/576 : ℚ) / 3 + (1/432 : ℚ) / 3 + (1/1296 : ℚ) / 3 +
    (1/972 : ℚ) / 3 + (1/1458 : ℚ) / 3 = 305 / 139968 ∧
    T < 305 / 139968 := by
  unfold T
  norm_num

/-- Assembly: given `S_2 ≤ 259/279936` and term bounds
`term_1 ≤ 1/13824 + (T - 259/279936)`-style inputs in the exact form
below, `S_1 ≤ T - 1/13824` and `S_0 ≤ T - 1/18432` follow by addition.
The term hypotheses are explicit; they are what the telescoping
propagation must supply. -/
theorem S1_S0_assembly {term0 term1 S2 : ℚ}
    (hS2 : S2 ≤ 259 / 279936)
    (hterm1 : term1 ≤ T - 1 / 13824 - 259 / 279936)
    (hterm0 : term0 ≤ T - 1 / 18432 - (T - 1 / 13824)) :
    term1 + S2 ≤ T - 1 / 13824 ∧ term0 + (term1 + S2) ≤ T - 1 / 18432 := by
  constructor <;> linarith

end R2TelescopingAssembly
end CollatzConjecture
