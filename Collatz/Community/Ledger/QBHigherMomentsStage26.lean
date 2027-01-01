import Mathlib

/-! [lean-i] lean-deee864d6161 stage26 BACKUP do-not-submit until
stage25 landed: conditional unnorm1/unnorm2 intervals from 1e-6
log-prime bound hypotheses (stage12+16 supply them), mirroring
stage9. Exact sign-aware Fraction endpoints: unnorm1 in
(0.0801944375, 0.080196375), true 0.08019545051664406;
unnorm2 in (0.01587432463174053, 0.01587563322549053), true
0.015874962880598458. Consumer: E[M]/E[M^2] intervals for the
kurtosis assembly. Kurtosis/moments/Gamma NOT established alone.
Suspect: linarith huge rational constants (stage9 pattern). -/

namespace CollatzConjecture.QBHigherMomentsStage26

open Real

theorem unnorm1_interval
    (h2 : 693147 / 1000000 < log 2 ∧ log 2 < 693148 / 1000000)
    (h3 : 1098612 / 1000000 < log 3 ∧ log 3 < 1098613 / 1000000)
    (h5 : 1609437 / 1000000 < log 5 ∧ log 5 < 1609438 / 1000000)
    (h13 : 2564949 / 1000000 < log 13 ∧ log 13 < 2564950 / 1000000)
    (h19 : 2944438 / 1000000 < log 19 ∧ log 19 < 2944439 / 1000000)
    (h29 : 3367295 / 1000000 < log 29 ∧ log 29 < 3367296 / 1000000) :
    1283111 / 16000000
        < (-13 / 16 : ℝ) * log 2 + (7 / 8 : ℝ) * log 3
          + (-1 / 16 : ℝ) * log 13 + (-1 / 8 : ℝ) * log 19
          + (1 / 16 : ℝ) * log 29
      ∧ (-13 / 16 : ℝ) * log 2 + (7 / 8 : ℝ) * log 3
          + (-1 / 16 : ℝ) * log 13 + (-1 / 8 : ℝ) * log 19
          + (1 / 16 : ℝ) * log 29
        < 641571 / 8000000 := by
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2,
    h13.1, h13.2, h19.1, h19.2, h29.1, h29.2]

theorem unnorm2_interval
    (h2 : 693147 / 1000000 < log 2 ∧ log 2 < 693148 / 1000000)
    (h3 : 1098612 / 1000000 < log 3 ∧ log 3 < 1098613 / 1000000)
    (h5 : 1609437 / 1000000 < log 5 ∧ log 5 < 1609438 / 1000000)
    (h13 : 2564949 / 1000000 < log 13 ∧ log 13 < 2564950 / 1000000)
    (h19 : 2944438 / 1000000 < log 19 ∧ log 19 < 2944439 / 1000000)
    (h29 : 3367295 / 1000000 < log 29 ∧ log 29 < 3367296 / 1000000) :
    63661806312029 / 4010363136000000
        < (-373741373 / 80207262720 : ℝ)
          + ((-125 / 256 : ℝ) * log 2 + (41 / 64 : ℝ) * log 3
            + (-1 / 32 : ℝ) * log 5 + (-13 / 256 : ℝ) * log 13
            + (-5 / 64 : ℝ) * log 19 + (5 / 256 : ℝ) * log 29)
      ∧ (-373741373 / 80207262720 : ℝ)
          + ((-125 / 256 : ℝ) * log 2 + (41 / 64 : ℝ) * log 3
            + (-1 / 32 : ℝ) * log 5 + (-13 / 256 : ℝ) * log 13
            + (-5 / 64 : ℝ) * log 19 + (5 / 256 : ℝ) * log 29)
        < 15916763562041 / 1002590784000000 := by
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2,
    h13.1, h13.2, h19.1, h19.2, h29.1, h29.2]

end CollatzConjecture.QBHigherMomentsStage26
