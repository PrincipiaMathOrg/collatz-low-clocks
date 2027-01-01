import Mathlib
import Collatz.Community.Ledger.QBHigherMomentsStage1

/-! [lean-i] lean-deee864d6161 stage3 BACKUP do-not-submit until
stage1 landed: log-join prime factorizations and exact assembly of
the A^3 / A^4 log-prime coefficients (logCoef3/logCoef4 of stage1),
plus inverse-moment endpoint data. Exact mirror (Python Fractions):
coefficients and ratParts reproduce E[M^3], E[M^4], E[1/M] targets;
integral/FTC assembly and log bounds remain later stages, nothing
about Q(B) is established by this file alone. -/

namespace CollatzConjecture.QBHigherMomentsStage3

open Real
open CollatzConjecture.QBHigherMomentsStage1

theorem log_join1 : log (256 / 243 : ℝ) = 8 * log 2 - 5 * log 3 := by
  rw [show (256 / 243 : ℝ) = 2 ^ 8 / 3 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem log_join2 : log (2432 / 2187 : ℝ)
    = 7 * log 2 + log 19 - 7 * log 3 := by
  rw [show (2432 / 2187 : ℝ) = (2 ^ 7 * 19) / 3 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem log_join3 : log (66560 / 59049 : ℝ)
    = 10 * log 2 + log 5 + log 13 - 10 * log 3 := by
  rw [show (66560 / 59049 : ℝ) = (2 ^ 10 * 5 * 13) / 3 ^ 10 by norm_num,
    Real.log_div (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem log_join4 : log (32 / 27 : ℝ) = 5 * log 2 - 3 * log 3 := by
  rw [show (32 / 27 : ℝ) = 2 ^ 5 / 3 ^ 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem log_join5 : log (74240 / 59049 : ℝ)
    = 9 * log 2 + log 5 + log 29 - 10 * log 3 := by
  rw [show (74240 / 59049 : ℝ) = (2 ^ 9 * 5 * 29) / 3 ^ 10 by norm_num,
    Real.log_div (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem log_join6 : log (3 / 2 : ℝ) = log 3 - log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num)]

/-- A^3-weighted log-join sum equals the stage1 logCoef3 combination. -/
theorem pieceLog3_eq :
    (1 / 8 : ℝ) ^ 3 * (log (256 / 243) - log 1)
      + (1 / 4 : ℝ) ^ 3 * (log (2432 / 2187) - log (256 / 243))
      + (3 / 8 : ℝ) ^ 3 * (log (66560 / 59049) - log (2432 / 2187))
      + (7 / 16 : ℝ) ^ 3 * (log (32 / 27) - log (66560 / 59049))
      + (3 / 16 : ℝ) ^ 3 * (log (74240 / 59049) - log (32 / 27))
      + (1 / 8 : ℝ) ^ 3 * (log (3 / 2) - log (74240 / 59049))
    = (-1039 / 4096 : ℝ) * log 2 + (371 / 1024 : ℝ) * log 3
      + (-27 / 1024 : ℝ) * log 5 + (-127 / 4096 : ℝ) * log 13
      + (-19 / 512 : ℝ) * log 19 + (19 / 4096 : ℝ) * log 29 := by
  rw [log_join1, log_join2, log_join3, log_join4, log_join5, log_join6,
    Real.log_one]
  ring

/-- A^4-weighted log-join sum equals the stage1 logCoef4 combination. -/
theorem pieceLog4_eq :
    (1 / 8 : ℝ) ^ 4 * (log (256 / 243) - log 1)
      + (1 / 4 : ℝ) ^ 4 * (log (2432 / 2187) - log (256 / 243))
      + (3 / 8 : ℝ) ^ 4 * (log (66560 / 59049) - log (2432 / 2187))
      + (7 / 16 : ℝ) ^ 4 * (log (32 / 27) - log (66560 / 59049))
      + (3 / 16 : ℝ) ^ 4 * (log (74240 / 59049) - log (32 / 27))
      + (1 / 8 : ℝ) ^ 4 * (log (3 / 2) - log (74240 / 59049))
    = (-8081 / 65536 : ℝ) * log 2 + (373 / 2048 : ℝ) * log 3
      + (-65 / 4096 : ℝ) * log 5 + (-1105 / 65536 : ℝ) * log 13
      + (-65 / 4096 : ℝ) * log 19 + (65 / 65536 : ℝ) * log 29 := by
  rw [log_join1, log_join2, log_join3, log_join4, log_join5, log_join6,
    Real.log_one]
  ring

/-- Inverse-moment antiderivative difference on one piece. -/
theorem antiInv_diff (A B c1 c2 : ℝ) :
    antiInv A B c2 - antiInv A B c1
      = (log (A * c2 + B) - log (A * c1 + B)) / A := by
  simp only [antiInv]
  ring

/-- Exact `A * join + B` endpoint values for the six pieces
(= join * M(join)); consecutive pieces share the middle values. -/
theorem inv_endpoints :
    (1 : ℚ) / 8 * 1 + 1328 / 19683 = 30307 / 157464
      ∧ (1 : ℚ) / 8 * (256 / 243) + 1328 / 19683 = 3920 / 19683
      ∧ (1 : ℚ) / 4 * (256 / 243) + (-1264 / 19683) = 3920 / 19683
      ∧ (1 : ℚ) / 4 * (2432 / 2187) + (-1264 / 19683) = 4208 / 19683
      ∧ (3 : ℚ) / 8 * (2432 / 2187) + (-4000 / 19683) = 4208 / 19683
      ∧ (3 : ℚ) / 8 * (66560 / 59049) + (-4000 / 19683) = 160 / 729
      ∧ (7 : ℚ) / 16 * (66560 / 59049) + (-16160 / 59049) = 160 / 729
      ∧ (7 : ℚ) / 16 * (32 / 27) + (-16160 / 59049) = 14458 / 59049
      ∧ (3 : ℚ) / 16 * (32 / 27) + 1336 / 59049 = 14458 / 59049
      ∧ (3 : ℚ) / 16 * (74240 / 59049) + 1336 / 59049 = 15256 / 59049
      ∧ (1 : ℚ) / 8 * (74240 / 59049) + 664 / 6561 = 15256 / 59049
      ∧ (1 : ℚ) / 8 * (3 / 2) + 664 / 6561 = 30307 / 104976 := by
  norm_num

end CollatzConjecture.QBHigherMomentsStage3
