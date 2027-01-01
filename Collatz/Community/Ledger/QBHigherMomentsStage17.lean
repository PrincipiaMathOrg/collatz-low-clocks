import Mathlib
import Collatz.Community.Ledger.QBHigherMomentsStage1
import Collatz.Community.Ledger.QBHigherMomentsStage9
import Collatz.Community.Ledger.QBHigherMomentsStage10
import Collatz.Community.Ledger.QBHigherMomentsStage12
import Collatz.Community.Ledger.QBHigherMomentsStage16

/-! [lean-i] lean-deee864d6161 stage17 BACKUP do-not-submit until
stages9,10,12,16 landed: unconditional normalized moment
intervals. Stage9 unnorm intervals (log-prime bounds now supplied
by stage12 log2/log3 + stage16 log5/13/19/29) divided by
log(3/2) via stage10, log(3/2) bounds from stage12.
Exact endpoints verified Fraction: E3 in
(0.00775606037453839, 0.007757843127552829) containing
0.007756914255035; E4 in (0.0015376866804275898,
0.0015385660755216119) containing 0.001538101921037.
The identification of the unnorm expression with the actual
Q(B) moment integral (FTC stage13/14 + 6-piece M hypothesis +
density) remains the consumer/final assembly; moments are NOT
established by this file alone. -/

namespace CollatzConjecture.QBHigherMomentsStage17

open Real
open CollatzConjecture.QBHigherMomentsStage1
open CollatzConjecture.QBHigherMomentsStage9
open CollatzConjecture.QBHigherMomentsStage10
open CollatzConjecture.QBHigherMomentsStage12
open CollatzConjecture.QBHigherMomentsStage16

theorem moment3_interval_uncond :
    3161134976689433757349 / 407569671204057904029696
        < ((ratPart3 : ℝ)
          + ((-1039 / 4096 : ℝ) * log 2 + (371 / 1024 : ℝ) * log 3
            + (-27 / 1024 : ℝ) * log 5 + (-127 / 4096 : ℝ) * log 13
            + (-19 / 512 : ℝ) * log 19 + (19 / 4096 : ℝ) * log 29))
          / log (3 / 2)
      ∧ ((ratPart3 : ℝ)
          + ((-1039 / 4096 : ℝ) * log 2 + (371 / 1024 : ℝ) * log 3
            + (-27 / 1024 : ℝ) * log 5 + (-127 / 4096 : ℝ) * log 13
            + (-19 / 512 : ℝ) * log 19 + (19 / 4096 : ℝ) * log 29))
          / log (3 / 2)
        < 1580926887328187791859 / 203784333007888871147520 :=
  moment3_interval
    (unnorm3_interval log_two_bounds log_three_bounds
      log_five_bounds log_thirteen_bounds log_nineteen_bounds
      log_twentynine_bounds)
    log_three_half_bounds

theorem moment4_interval_uncond :
    235626801202006703383034557411 / 153234598570161989243448626970624
        < ((ratPart4 : ℝ)
          + ((-8081 / 65536 : ℝ) * log 2 + (373 / 2048 : ℝ) * log 3
            + (-65 / 4096 : ℝ) * log 5 + (-1105 / 65536 : ℝ) * log 13
            + (-65 / 4096 : ℝ) * log 19 + (65 / 65536 : ℝ) * log 29))
          / log (3 / 2)
      ∧ ((ratPart4 : ℝ)
          + ((-8081 / 65536 : ℝ) * log 2 + (373 / 2048 : ℝ) * log 3
            + (-65 / 4096 : ℝ) * log 5 + (-1105 / 65536 : ℝ) * log 13
            + (-65 / 4096 : ℝ) * log 19 + (65 / 65536 : ℝ) * log 29))
          / log (3 / 2)
        < 471521946995926929278944536263
          / 306468441295944572263000584683520 :=
  moment4_interval
    (unnorm4_interval log_two_bounds log_three_bounds
      log_five_bounds log_thirteen_bounds log_nineteen_bounds
      log_twentynine_bounds)
    log_three_half_bounds

end CollatzConjecture.QBHigherMomentsStage17
