import Mathlib
import Collatz.Community.Ledger.BandJ2Stage7
import Collatz.Community.Ledger.BandJ2Stage77
import Collatz.Community.Ledger.BandJ2Stage79

/-! Stage80 lean-282e40ac071f DO NOT SUBMIT until stage79 verdict:
concrete-alpha/t nonpositive-c full strict corner triples:
m>=6, alpha=(3/2)^(m+2)*(1/2)^a, t=(2/3)^(m+2), with explicit
1<alpha and alpha*t<1 hypotheses and c<=0. t bounds discharged
from stage7. gap_other assembly, concrete predicate identification,
persistence, gamma and StepOnS are NOT established here. -/
namespace BandJ2Stage80

open BandJ2Stage7 BandJ2Stage61 BandJ2Stage77

theorem corner_triples_concrete_of_nonpos {m a : ℕ} {c : ℝ}
    (hm : 6 ≤ m)
    (h1 : 1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
    (h2 : ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2)) < 1)
    (hc : c ≤ 0) :
    (gapACDE (-13 / 8) (1 / 4) (3 / 2) 1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) (1 / ((2 / 3 : ℝ) ^ (m + 2))) c < 0
      ∧ gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) (22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (m + 2)))
        < gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) c
      ∧ gapEACD (-13 / 8) (13 / 8) (5 / 4) (1 / 4) (1 / 4) (3 / 2) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) (22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (m + 2)))
        < gapEACD (-13 / 8) (13 / 8) (5 / 4) (1 / 4) (1 / 4) (3 / 2) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) c)
    ∧ (gapACDE (-47 / 16) (1 / 4) (9 / 4) 1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) (1 / ((2 / 3 : ℝ) ^ (m + 2))) c < 0
      ∧ gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) (50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (m + 2)))
        < gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) c
      ∧ gapEACD (-47 / 16) (47 / 16) (7 / 8) (1 / 4) (1 / 4) (9 / 4) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) (50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (m + 2)))
        < gapEACD (-47 / 16) (47 / 16) (7 / 8) (1 / 4) (1 / 4) (9 / 4) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) c)
    ∧ (gapACDE (-157 / 32) (1 / 4) (27 / 8) 1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) (1 / ((2 / 3 : ℝ) ^ (m + 2))) c < 0
      ∧ gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) (118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (m + 2)))
        < gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) c
      ∧ gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) (118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (m + 2)))
        < gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) c) :=
  corner_triples_of_nonpos (by positivity)
    (le_trans (t_le_of_m_ge_six hm) (by norm_num)) h1 h2 hc

end BandJ2Stage80
