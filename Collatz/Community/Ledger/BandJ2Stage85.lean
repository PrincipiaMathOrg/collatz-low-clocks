import Mathlib
import Collatz.Community.Ledger.BandJ2Stage7
import Collatz.Community.Ledger.BandJ2Stage79
import Collatz.Community.Ledger.BandJ2Stage82
import Collatz.Community.Ledger.BandJ2Stage84

/-! Stage85 lean-282e40ac071f DO NOT SUBMIT until stage84 verdict:
concrete-alpha/t single-bound full nonstrict corner triples:
m>=6, 1<=a, explicit 1<alpha, c<=hi2(d=3) at concrete t.
alpha*t<1 discharged stage82, t bounds stage7. gap_other
assembly, concrete predicate, persistence, gamma, StepOnS NOT
established. -/
namespace BandJ2Stage85

open BandJ2Stage7 BandJ2Stage61 BandJ2Stage79 BandJ2Stage82

theorem corner_triples_le_concrete_single_bound {m a : ℕ} {c : ℝ}
    (hm : 6 ≤ m) (ha : 1 ≤ a)
    (h1 : 1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
    (hc : c ≤ 118 / 157 - (128 / 157) * (2 / 3 : ℝ) ^ (m + 2)) :
    (gapACDE (-13 / 8) (1 / 4) (3 / 2) 1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) (1 / ((2 / 3 : ℝ) ^ (m + 2))) c ≤ 0
      ∧ gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) (22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (m + 2)))
        ≤ gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) c
      ∧ gapEACD (-13 / 8) (13 / 8) (5 / 4) (1 / 4) (1 / 4) (3 / 2) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) (22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (m + 2)))
        ≤ gapEACD (-13 / 8) (13 / 8) (5 / 4) (1 / 4) (1 / 4) (3 / 2) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) c)
    ∧ (gapACDE (-47 / 16) (1 / 4) (9 / 4) 1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) (1 / ((2 / 3 : ℝ) ^ (m + 2))) c ≤ 0
      ∧ gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) (50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (m + 2)))
        ≤ gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) c
      ∧ gapEACD (-47 / 16) (47 / 16) (7 / 8) (1 / 4) (1 / 4) (9 / 4) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) (50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (m + 2)))
        ≤ gapEACD (-47 / 16) (47 / 16) (7 / 8) (1 / 4) (1 / 4) (9 / 4) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) c)
    ∧ (gapACDE (-157 / 32) (1 / 4) (27 / 8) 1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) (1 / ((2 / 3 : ℝ) ^ (m + 2))) c ≤ 0
      ∧ gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) (118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (m + 2)))
        ≤ gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) c
      ∧ gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) (118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (m + 2)))
        ≤ gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8) ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) (((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2))) c) :=
  corner_triples_le_of_single_bound (by positivity)
    (le_trans (t_le_of_m_ge_six hm) (by norm_num)) h1
    (alpha_mul_t_lt_one_of_a_pos ha) hc

end BandJ2Stage85
