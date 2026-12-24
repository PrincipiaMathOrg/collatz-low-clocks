import Mathlib
import Collatz.Community.Ledger.QBHigherMomentsStage1
import Collatz.Community.Ledger.QBHigherMomentsStage7

/-! [lean-i] lean-deee864d6161 stage9 BACKUP do-not-submit until
stages1+7 landed: conditional unnormalized-moment intervals from
1e-6 log-prime bound hypotheses (consumer must supply/prove them;
log2/log3 d9 bounds in Mathlib are stronger, 5/13/19/29 remain
open). Endpoints are exact rationals, sign-aware: negative
coefficients take the upper log bound for the lower endpoint.
Exact mirror (Python Fraction): unnorm3 in
(0.0031448187758225826, 0.003145533863713208), true
0.0031451580770037197; unnorm4 in
(0.0006234796675662532, 0.0006238346938113703), true
0.0006236466616946869. FTC/integral assembly and the log-prime
bounds themselves remain later stages; Q(B) moments are NOT
established by this file alone. Suspect: linarith with huge
rational constants after unfolding ratPart3/ratPart4. -/

namespace CollatzConjecture.QBHigherMomentsStage9

open Real
open CollatzConjecture.QBHigherMomentsStage1
open CollatzConjecture.QBHigherMomentsStage7

theorem unnorm3_interval
    (h2 : 693147 / 1000000 < log 2 ∧ log 2 < 693148 / 1000000)
    (h3 : 1098612 / 1000000 < log 3 ∧ log 3 < 1098613 / 1000000)
    (h5 : 1609437 / 1000000 < log 5 ∧ log 5 < 1609438 / 1000000)
    (h13 : 2564949 / 1000000 < log 13 ∧ log 13 < 2564950 / 1000000)
    (h19 : 2944438 / 1000000 < log 19 ∧ log 19 < 2944439 / 1000000)
    (h29 : 3367295 / 1000000 < log 29 ∧ log 29 < 3367296 / 1000000) :
    3161134976689433757349 / 1005188280161734656000000
        < (ratPart3 : ℝ)
          + ((-1039 / 4096 : ℝ) * log 2 + (371 / 1024 : ℝ) * log 3
            + (-27 / 1024 : ℝ) * log 5 + (-127 / 4096 : ℝ) * log 13
            + (-19 / 512 : ℝ) * log 19 + (19 / 4096 : ℝ) * log 29)
      ∧ (ratPart3 : ℝ)
          + ((-1039 / 4096 : ℝ) * log 2 + (371 / 1024 : ℝ) * log 3
            + (-27 / 1024 : ℝ) * log 5 + (-127 / 4096 : ℝ) * log 13
            + (-19 / 512 : ℝ) * log 19 + (19 / 4096 : ℝ) * log 29)
        < 1580926887328187791859 / 502594140080867328000000 := by
  simp only [ratPart3]
  push_cast
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2,
    h13.1, h13.2, h19.1, h19.2, h29.1, h29.2]

theorem unnorm4_interval
    (h2 : 693147 / 1000000 < log 2 ∧ log 2 < 693148 / 1000000)
    (h3 : 1098612 / 1000000 < log 3 ∧ log 3 < 1098613 / 1000000)
    (h5 : 1609437 / 1000000 < log 5 ∧ log 5 < 1609438 / 1000000)
    (h13 : 2564949 / 1000000 < log 13 ∧ log 13 < 2564950 / 1000000)
    (h19 : 2944438 / 1000000 < log 19 ∧ log 19 < 2944439 / 1000000)
    (h29 : 3367295 / 1000000 < log 29 ∧ log 29 < 3367296 / 1000000) :
    235626801202006703383034557411 / 377922189703111948334628864000000
        < (ratPart4 : ℝ)
          + ((-8081 / 65536 : ℝ) * log 2 + (373 / 2048 : ℝ) * log 3
            + (-65 / 4096 : ℝ) * log 5 + (-1105 / 65536 : ℝ) * log 13
            + (-65 / 4096 : ℝ) * log 19 + (65 / 65536 : ℝ) * log 29)
      ∧ (ratPart4 : ℝ)
          + ((-8081 / 65536 : ℝ) * log 2 + (373 / 2048 : ℝ) * log 3
            + (-65 / 4096 : ℝ) * log 5 + (-1105 / 65536 : ℝ) * log 13
            + (-65 / 4096 : ℝ) * log 19 + (65 / 65536 : ℝ) * log 29)
        < 471521946995926929278944536263 / 755844379406223896669257728000000 := by
  simp only [ratPart4]
  push_cast
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2,
    h13.1, h13.2, h19.1, h19.2, h29.1, h29.2]

end CollatzConjecture.QBHigherMomentsStage9
