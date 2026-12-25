import Mathlib
import Collatz.Community.Ledger.QBHigherMomentsStage1
import Collatz.Community.Ledger.QBHigherMomentsStage3

/-! [lean-i] lean-deee864d6161 stage7 BACKUP do-not-submit until
stages1+3 landed: unnormalized moment assemblies. Sum of the six
anti3 (resp. anti4) endpoint differences equals ratPart3 (resp.
ratPart4) plus the exact log-prime coefficient combination of
stage1/stage3. Exact mirror: ratParts match finite-piece sums and
E[M^3]=0.007756914255035, E[M^4]=0.001538101921037 after division
by log(3/2). FTC/integral assembly and log bounds remain later
stages; Q(B) moments are NOT established by this file alone.
Suspect: ring normalization cost on huge rational constants; split
log/rational parts (stage2+stage3+stage4 route) if a check is slow. -/

namespace CollatzConjecture.QBHigherMomentsStage7

open Real
open CollatzConjecture.QBHigherMomentsStage1
open CollatzConjecture.QBHigherMomentsStage3

theorem unnorm3_eq :
    (anti3 (1 / 8) (1328 / 19683) (256 / 243)
        - anti3 (1 / 8) (1328 / 19683) 1)
      + (anti3 (1 / 4) (-1264 / 19683) (2432 / 2187)
        - anti3 (1 / 4) (-1264 / 19683) (256 / 243))
      + (anti3 (3 / 8) (-4000 / 19683) (66560 / 59049)
        - anti3 (3 / 8) (-4000 / 19683) (2432 / 2187))
      + (anti3 (7 / 16) (-16160 / 59049) (32 / 27)
        - anti3 (7 / 16) (-16160 / 59049) (66560 / 59049))
      + (anti3 (3 / 16) (1336 / 59049) (74240 / 59049)
        - anti3 (3 / 16) (1336 / 59049) (32 / 27))
      + (anti3 (1 / 8) (664 / 6561) (3 / 2)
        - anti3 (1 / 8) (664 / 6561) (74240 / 59049))
    = (ratPart3 : ℝ)
      + ((-1039 / 4096 : ℝ) * log 2 + (371 / 1024 : ℝ) * log 3
        + (-27 / 1024 : ℝ) * log 5 + (-127 / 4096 : ℝ) * log 13
        + (-19 / 512 : ℝ) * log 19 + (19 / 4096 : ℝ) * log 29) := by
  simp only [anti3]
  rw [log_join1, log_join2, log_join3, log_join4, log_join5, log_join6,
    Real.log_one]
  simp only [ratPart3]
  push_cast
  ring

theorem unnorm4_eq :
    (anti4 (1 / 8) (1328 / 19683) (256 / 243)
        - anti4 (1 / 8) (1328 / 19683) 1)
      + (anti4 (1 / 4) (-1264 / 19683) (2432 / 2187)
        - anti4 (1 / 4) (-1264 / 19683) (256 / 243))
      + (anti4 (3 / 8) (-4000 / 19683) (66560 / 59049)
        - anti4 (3 / 8) (-4000 / 19683) (2432 / 2187))
      + (anti4 (7 / 16) (-16160 / 59049) (32 / 27)
        - anti4 (7 / 16) (-16160 / 59049) (66560 / 59049))
      + (anti4 (3 / 16) (1336 / 59049) (74240 / 59049)
        - anti4 (3 / 16) (1336 / 59049) (32 / 27))
      + (anti4 (1 / 8) (664 / 6561) (3 / 2)
        - anti4 (1 / 8) (664 / 6561) (74240 / 59049))
    = (ratPart4 : ℝ)
      + ((-8081 / 65536 : ℝ) * log 2 + (373 / 2048 : ℝ) * log 3
        + (-65 / 4096 : ℝ) * log 5 + (-1105 / 65536 : ℝ) * log 13
        + (-65 / 4096 : ℝ) * log 19 + (65 / 65536 : ℝ) * log 29) := by
  simp only [anti4]
  rw [log_join1, log_join2, log_join3, log_join4, log_join5, log_join6,
    Real.log_one]
  simp only [ratPart4]
  push_cast
  ring

end CollatzConjecture.QBHigherMomentsStage7
