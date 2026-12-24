import Mathlib
import Collatz.Community.Ledger.BandJ2Stage7
import Collatz.Community.Ledger.BandJ2Stage75
import Collatz.Community.Ledger.BandJ2Stage90

/-! Stage91 lean-282e40ac071f DO NOT SUBMIT until stage90 verdict:
concrete-t hi2 ordering hi2(d=3)<hi2(d=2)<hi2(d=1) at
t=(2/3)^(m+2), m>=6 (stage75 at stage7 t bounds). Stage only;
gap_other assembly, concrete predicate, persistence, gamma,
StepOnS NOT established. -/
namespace BandJ2Stage91

open BandJ2Stage7 BandJ2Stage75

theorem hi2_3_lt_hi2_2_concrete {m : ℕ} (hm : 6 ≤ m) :
    118 / 157 - (128 / 157) * (2 / 3 : ℝ) ^ (m + 2)
      < 50 / 47 - (64 / 47) * (2 / 3 : ℝ) ^ (m + 2) :=
  hi2_3_lt_hi2_2 (t_pos m).le
    (le_trans (t_le_of_m_ge_six hm) (by norm_num))

theorem hi2_2_lt_hi2_1_concrete {m : ℕ} (hm : 6 ≤ m) :
    50 / 47 - (64 / 47) * (2 / 3 : ℝ) ^ (m + 2)
      < 22 / 13 - (32 / 13) * (2 / 3 : ℝ) ^ (m + 2) :=
  hi2_2_lt_hi2_1 (t_pos m).le
    (le_trans (t_le_of_m_ge_six hm) (by norm_num))

theorem hi2_3_lt_hi2_1_concrete {m : ℕ} (hm : 6 ≤ m) :
    118 / 157 - (128 / 157) * (2 / 3 : ℝ) ^ (m + 2)
      < 22 / 13 - (32 / 13) * (2 / 3 : ℝ) ^ (m + 2) :=
  hi2_3_lt_hi2_1 (t_pos m).le
    (le_trans (t_le_of_m_ge_six hm) (by norm_num))

end BandJ2Stage91
