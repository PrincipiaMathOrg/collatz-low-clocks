import Collatz.Community.Ledger.EntropyCapSymmetryCore

namespace EntropyCapRate

/-- Fourth staged slice for the entropy-cap beta word-schema
ball count. Exact abstract facts only: edge binomial values
`C(P,0) = C(P,P) = 1` and `C(P,1) = P`; the stated rate
satisfies `8 < beta*^2 < 81/10` for
`beta* = 28395137305/10^10`; and `(beta*/3)^P` is strictly
decreasing in `P`. Schema/ball identification, entropy formula
for beta*, polynomial factor, and any StepOnS sparse-cover
buyer remain unproved; per the critic steer this rate statement
gives Q at no single caller. -/
theorem choose_edges (P : ℕ) :
    Nat.choose P 0 = 1 ∧ Nat.choose P P = 1 ∧
    Nat.choose P 1 = P := by
  exact ⟨Nat.choose_zero_right P, Nat.choose_self P,
    Nat.choose_one_right P⟩

theorem beta_sq_bounds :
    (8 : ℚ) < (28395137305 / 10000000000) ^ 2 ∧
    ((28395137305 : ℚ) / 10000000000) ^ 2 < 81 / 10 := by
  norm_num

theorem beta_div_three_pow_strictAnti (P : ℕ) :
    ((28395137305 : ℚ) / 10000000000 / 3) ^ (P + 1)
      < ((28395137305 : ℚ) / 10000000000 / 3) ^ P := by
  rw [pow_succ]
  have h : (0 : ℚ)
      < ((28395137305 : ℚ) / 10000000000 / 3) ^ P := by positivity
  have hlt : (28395137305 : ℚ) / 10000000000 / 3 < 1 := by norm_num
  nlinarith [h, hlt]

theorem package (P : ℕ) :
    Nat.choose P 1 = P ∧
    ((28395137305 : ℚ) / 10000000000 / 3) ^ (P + 1)
      < ((28395137305 : ℚ) / 10000000000 / 3) ^ P :=
  ⟨Nat.choose_one_right P, beta_div_three_pow_strictAnti P⟩

end EntropyCapRate
