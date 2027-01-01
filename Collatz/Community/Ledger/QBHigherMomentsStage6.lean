import Mathlib
import Collatz.Community.Ledger.QBHigherMomentsStage1
import Collatz.Community.Ledger.QBHigherMomentsStage3

/-! [lean-i] lean-deee864d6161 stage6 BACKUP do-not-submit until
stages1+3 landed: inverse-moment unnormalized assembly. Sum of the
six antiInv endpoint differences equals the exact 6-term log form
(endpoint values A*join+B from stage3 inv_endpoints, exact mirror
E[1/M] unnormalized / log(3/2) = 5.060227368131). FTC/integral
assembly and log bounds remain later stages; Q(B) inverse moment is
NOT established by this file alone. -/

namespace CollatzConjecture.QBHigherMomentsStage6

open Real
open CollatzConjecture.QBHigherMomentsStage1
open CollatzConjecture.QBHigherMomentsStage3

theorem inv_unnorm_eq :
    (antiInv (1 / 8) (1328 / 19683) (256 / 243)
        - antiInv (1 / 8) (1328 / 19683) 1)
      + (antiInv (1 / 4) (-1264 / 19683) (2432 / 2187)
        - antiInv (1 / 4) (-1264 / 19683) (256 / 243))
      + (antiInv (3 / 8) (-4000 / 19683) (66560 / 59049)
        - antiInv (3 / 8) (-4000 / 19683) (2432 / 2187))
      + (antiInv (7 / 16) (-16160 / 59049) (32 / 27)
        - antiInv (7 / 16) (-16160 / 59049) (66560 / 59049))
      + (antiInv (3 / 16) (1336 / 59049) (74240 / 59049)
        - antiInv (3 / 16) (1336 / 59049) (32 / 27))
      + (antiInv (1 / 8) (664 / 6561) (3 / 2)
        - antiInv (1 / 8) (664 / 6561) (74240 / 59049))
    = 8 * (log (3920 / 19683) - log (30307 / 157464))
      + 4 * (log (4208 / 19683) - log (3920 / 19683))
      + (8 / 3) * (log (160 / 729) - log (4208 / 19683))
      + (16 / 7) * (log (14458 / 59049) - log (160 / 729))
      + (16 / 3) * (log (15256 / 59049) - log (14458 / 59049))
      + 8 * (log (30307 / 104976) - log (15256 / 59049)) := by
  rw [antiInv_diff, antiInv_diff, antiInv_diff, antiInv_diff,
    antiInv_diff, antiInv_diff]
  rw [show (1 / 8 : ℝ) * (256 / 243) + 1328 / 19683
      = 3920 / 19683 by norm_num,
    show (1 / 8 : ℝ) * 1 + 1328 / 19683 = 30307 / 157464 by norm_num,
    show (1 / 4 : ℝ) * (2432 / 2187) + (-1264 / 19683)
      = 4208 / 19683 by norm_num,
    show (1 / 4 : ℝ) * (256 / 243) + (-1264 / 19683)
      = 3920 / 19683 by norm_num,
    show (3 / 8 : ℝ) * (66560 / 59049) + (-4000 / 19683)
      = 160 / 729 by norm_num,
    show (3 / 8 : ℝ) * (2432 / 2187) + (-4000 / 19683)
      = 4208 / 19683 by norm_num,
    show (7 / 16 : ℝ) * (32 / 27) + (-16160 / 59049)
      = 14458 / 59049 by norm_num,
    show (7 / 16 : ℝ) * (66560 / 59049) + (-16160 / 59049)
      = 160 / 729 by norm_num,
    show (3 / 16 : ℝ) * (74240 / 59049) + 1336 / 59049
      = 15256 / 59049 by norm_num,
    show (3 / 16 : ℝ) * (32 / 27) + 1336 / 59049
      = 14458 / 59049 by norm_num,
    show (1 / 8 : ℝ) * (3 / 2) + 664 / 6561
      = 30307 / 104976 by norm_num,
    show (1 / 8 : ℝ) * (74240 / 59049) + 664 / 6561
      = 15256 / 59049 by norm_num]
  ring

/-- Inverse moment from its unnormalized value, divided by the
density normalization `log (3/2)` (definition-level bridge). -/
theorem inv_moment_eq_of_unnorm (unnorm : ℝ)
    (h : unnorm = 8 * (log (3920 / 19683) - log (30307 / 157464))
      + 4 * (log (4208 / 19683) - log (3920 / 19683))
      + (8 / 3) * (log (160 / 729) - log (4208 / 19683))
      + (16 / 7) * (log (14458 / 59049) - log (160 / 729))
      + (16 / 3) * (log (15256 / 59049) - log (14458 / 59049))
      + 8 * (log (30307 / 104976) - log (15256 / 59049))) :
    unnorm / log (3 / 2)
      = (8 * (log (3920 / 19683) - log (30307 / 157464))
        + 4 * (log (4208 / 19683) - log (3920 / 19683))
        + (8 / 3) * (log (160 / 729) - log (4208 / 19683))
        + (16 / 7) * (log (14458 / 59049) - log (160 / 729))
        + (16 / 3) * (log (15256 / 59049) - log (14458 / 59049))
        + 8 * (log (30307 / 104976) - log (15256 / 59049)))
        / log (3 / 2) := by
  rw [h]

end CollatzConjecture.QBHigherMomentsStage6
