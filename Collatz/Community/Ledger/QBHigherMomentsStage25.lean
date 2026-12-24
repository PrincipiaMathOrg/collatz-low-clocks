import Mathlib
import Collatz.Community.Ledger.QBHigherMomentsStage1
import Collatz.Community.Ledger.QBHigherMomentsStage3

/-! [lean-i] lean-deee864d6161 stage25 BACKUP do-not-submit until
stage24 landed: first/second unnormalized moment exact forms,
supplying the E[M]/E[M^2] inputs the kurtosis consumer needs
(stage22 gives E3/E4/inverse only). Exact mirror (Python Fraction
+ prime factorization of joins): unnorm1 =
-13/16 log2 + 7/8 log3 - 1/16 log13 - 1/8 log19 + 1/16 log29
(rational part 0), value 0.08019545051664406, E[M]=0.197786317276037;
unnorm2 = -373741373/80207262720 -125/256 log2 + 41/64 log3
- 1/32 log5 - 13/256 log13 - 5/64 log19 + 5/256 log29,
value 0.015874962880598458, E[M^2]=0.039152475917517.
Kurtosis itself (central4/var^2, paper 1.5931918) is NOT proved
here; FTC/integral identification for k=1,2 remains a later stage
mirroring stages13/18. Moments/Gamma NOT established alone. -/

namespace CollatzConjecture.QBHigherMomentsStage25

open Real
open CollatzConjecture.QBHigherMomentsStage1
open CollatzConjecture.QBHigherMomentsStage3

/-- Antiderivative of `(A + B/th) / th`. -/
noncomputable def anti1 (A B th : ℝ) : ℝ :=
  A * log th - B / th ^ 1

/-- Antiderivative of `(A + B/th)^2 / th`. -/
noncomputable def anti2 (A B th : ℝ) : ℝ :=
  A ^ 2 * log th - (2 * A * B) / th ^ 1 - (B ^ 2 / 2) / th ^ 2

theorem integrand1_expand (A B th : ℝ) (hth : th ≠ 0) :
    (A + B / th) / th = A / th + B / th ^ 2 := by
  field_simp <;> ring

theorem integrand2_expand (A B th : ℝ) (hth : th ≠ 0) :
    (A + B / th) ^ 2 / th
      = A ^ 2 / th + 2 * A * B / th ^ 2 + B ^ 2 / th ^ 3 := by
  field_simp <;> ring

theorem deriv_anti1 (A B th : ℝ) (hth : th ≠ 0) :
    deriv (anti1 A B) th = (A + B / th) / th := by
  have hlog : HasDerivAt (fun x => A * log x) (A * th⁻¹) th :=
    (Real.hasDerivAt_log hth).const_mul _
  have h := hlog.sub (hasDerivAt_const_div_pow B 1 th hth)
  rw [integrand1_expand A B th hth]
  convert h.deriv using 1
  · congr 1
  · field_simp <;> ring

theorem deriv_anti2 (A B th : ℝ) (hth : th ≠ 0) :
    deriv (anti2 A B) th = (A + B / th) ^ 2 / th := by
  have hlog : HasDerivAt (fun x => A ^ 2 * log x) (A ^ 2 * th⁻¹) th :=
    (Real.hasDerivAt_log hth).const_mul _
  have h := (hlog.sub (hasDerivAt_const_div_pow (2 * A * B) 1 th hth)).sub
    (hasDerivAt_const_div_pow (B ^ 2 / 2) 2 th hth)
  rw [integrand2_expand A B th hth]
  convert h.deriv using 1
  · congr 1
  · field_simp <;> ring

theorem unnorm1_eq :
    (anti1 (1 / 8) (1328 / 19683) (256 / 243)
        - anti1 (1 / 8) (1328 / 19683) 1)
      + (anti1 (1 / 4) (-1264 / 19683) (2432 / 2187)
        - anti1 (1 / 4) (-1264 / 19683) (256 / 243))
      + (anti1 (3 / 8) (-4000 / 19683) (66560 / 59049)
        - anti1 (3 / 8) (-4000 / 19683) (2432 / 2187))
      + (anti1 (7 / 16) (-16160 / 59049) (32 / 27)
        - anti1 (7 / 16) (-16160 / 59049) (66560 / 59049))
      + (anti1 (3 / 16) (1336 / 59049) (74240 / 59049)
        - anti1 (3 / 16) (1336 / 59049) (32 / 27))
      + (anti1 (1 / 8) (664 / 6561) (3 / 2)
        - anti1 (1 / 8) (664 / 6561) (74240 / 59049))
    = (-13 / 16 : ℝ) * log 2 + (7 / 8 : ℝ) * log 3
      + (-1 / 16 : ℝ) * log 13 + (-1 / 8 : ℝ) * log 19
      + (1 / 16 : ℝ) * log 29 := by
  simp only [anti1]
  rw [log_join1, log_join2, log_join3, log_join4, log_join5, log_join6,
    Real.log_one]
  ring

theorem unnorm2_eq :
    (anti2 (1 / 8) (1328 / 19683) (256 / 243)
        - anti2 (1 / 8) (1328 / 19683) 1)
      + (anti2 (1 / 4) (-1264 / 19683) (2432 / 2187)
        - anti2 (1 / 4) (-1264 / 19683) (256 / 243))
      + (anti2 (3 / 8) (-4000 / 19683) (66560 / 59049)
        - anti2 (3 / 8) (-4000 / 19683) (2432 / 2187))
      + (anti2 (7 / 16) (-16160 / 59049) (32 / 27)
        - anti2 (7 / 16) (-16160 / 59049) (66560 / 59049))
      + (anti2 (3 / 16) (1336 / 59049) (74240 / 59049)
        - anti2 (3 / 16) (1336 / 59049) (32 / 27))
      + (anti2 (1 / 8) (664 / 6561) (3 / 2)
        - anti2 (1 / 8) (664 / 6561) (74240 / 59049))
    = (-373741373 / 80207262720 : ℝ)
      + ((-125 / 256 : ℝ) * log 2 + (41 / 64 : ℝ) * log 3
        + (-1 / 32 : ℝ) * log 5 + (-13 / 256 : ℝ) * log 13
        + (-5 / 64 : ℝ) * log 19 + (5 / 256 : ℝ) * log 29) := by
  simp only [anti2]
  rw [log_join1, log_join2, log_join3, log_join4, log_join5, log_join6,
    Real.log_one]
  ring

end CollatzConjecture.QBHigherMomentsStage25
