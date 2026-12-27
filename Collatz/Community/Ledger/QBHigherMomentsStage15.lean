import Mathlib
import Collatz.Community.Ledger.QBHigherMomentsStage6

/-! [lean-i] lean-deee864d6161 stage15 BACKUP do-not-submit
until stage6 landed: inverse-moment unnormalized value in
prime-log coefficient form. Exact mirror (Fraction factorint):
coefficients log2 88/21, log3 104/7, log5 92/21, log7 8,
log263 4/3, log1907 -8/3, log7229 -64/21 (log30307 cancels);
unnorm = 2.051745636870971, /log(3/2) = 5.060227368131.
Endpoint factorizations: 3920=2^4*5*7^2, 4208=2^4*263,
160=2^5*5, 14458=2*7229, 15256=2^3*1907, denominators
19683=3^9, 157464=2^3*3^9, 729=3^6, 59049=3^10,
104976=2^4*3^8. Q(B) inverse moment is NOT established by
this file alone. Suspect: log_mul/log_pow rw chain length. -/

namespace CollatzConjecture.QBHigherMomentsStage15

open Real
open CollatzConjecture.QBHigherMomentsStage6

theorem inv_unnorm_prime_eq :
    8 * (log (3920 / 19683) - log (30307 / 157464))
      + 4 * (log (4208 / 19683) - log (3920 / 19683))
      + (8 / 3) * (log (160 / 729) - log (4208 / 19683))
      + (16 / 7) * (log (14458 / 59049) - log (160 / 729))
      + (16 / 3) * (log (15256 / 59049) - log (14458 / 59049))
      + 8 * (log (30307 / 104976) - log (15256 / 59049))
    = (88 / 21 : ℝ) * log 2 + (104 / 7 : ℝ) * log 3
      + (92 / 21 : ℝ) * log 5 + 8 * log 7
      + (4 / 3 : ℝ) * log 263 + (-8 / 3 : ℝ) * log 1907
      + (-64 / 21 : ℝ) * log 7229 := by
  have e1 : log (3920 / 19683 : ℝ)
      = 4 * log 2 + log 5 + 2 * log 7 - 9 * log 3 := by
    rw [show (3920 / 19683 : ℝ) = (2 ^ 4 * 5 * 7 ^ 2) / 3 ^ 9 by norm_num,
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have e2 : log (30307 / 157464 : ℝ)
      = log 30307 - 3 * log 2 - 9 * log 3 := by
    rw [show (30307 / 157464 : ℝ) = 30307 / (2 ^ 3 * 3 ^ 9) by norm_num,
      Real.log_div (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have e3 : log (4208 / 19683 : ℝ)
      = 4 * log 2 + log 263 - 9 * log 3 := by
    rw [show (4208 / 19683 : ℝ) = (2 ^ 4 * 263) / 3 ^ 9 by norm_num,
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have e4 : log (160 / 729 : ℝ)
      = 5 * log 2 + log 5 - 6 * log 3 := by
    rw [show (160 / 729 : ℝ) = (2 ^ 5 * 5) / 3 ^ 6 by norm_num,
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have e5 : log (14458 / 59049 : ℝ)
      = log 2 + log 7229 - 10 * log 3 := by
    rw [show (14458 / 59049 : ℝ) = (2 * 7229) / 3 ^ 10 by norm_num,
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  have e6 : log (15256 / 59049 : ℝ)
      = 3 * log 2 + log 1907 - 10 * log 3 := by
    rw [show (15256 / 59049 : ℝ) = (2 ^ 3 * 1907) / 3 ^ 10 by norm_num,
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have e7 : log (30307 / 104976 : ℝ)
      = log 30307 - 4 * log 2 - 8 * log 3 := by
    rw [show (30307 / 104976 : ℝ) = 30307 / (2 ^ 4 * 3 ^ 8) by norm_num,
      Real.log_div (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [e1, e2, e3, e4, e5, e6, e7]
  ring

end CollatzConjecture.QBHigherMomentsStage15
