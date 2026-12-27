import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage7

/-! Stage8 draft lean-282e40ac071f DO NOT SUBMIT until stage7 landed
and import probe passes: concrete-t instantiation of the stage1 j=2
sign theorems. For m >= 6 and t = (2/3)^(m+2) (stage7 t<1), each
j=2 gap sign is exactly alpha versus its threshold T. Concrete
CDEA predicate identification NOT in this file. -/
namespace BandJ2Stage8

open BandJ2Stage1 BandJ2Stage7

theorem gapD2_1_sign_concrete (alpha : ℝ) {m : ℕ} (hm : 6 ≤ m) :
    (gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ↔ (8 / 3 : ℝ) < alpha)
      ∧ (gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) = 0 ↔ alpha = (8 / 3))
      ∧ (0 < gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ↔ alpha < (8 / 3)) :=
  gapD2_1_sign alpha (t_lt_one_of_m_ge_six hm)

theorem gapE2_1_sign_concrete (alpha : ℝ) {m : ℕ} (hm : 6 ≤ m) :
    (gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ↔ (8 / 3 : ℝ) < alpha)
      ∧ (gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) = 0 ↔ alpha = (8 / 3))
      ∧ (0 < gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ↔ alpha < (8 / 3)) :=
  gapE2_1_sign alpha (t_lt_one_of_m_ge_six hm)

theorem gapD2_2_sign_concrete (alpha : ℝ) {m : ℕ} (hm : 6 ≤ m) :
    (gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ↔ (16 / 9 : ℝ) < alpha)
      ∧ (gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) = 0 ↔ alpha = (16 / 9))
      ∧ (0 < gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ↔ alpha < (16 / 9)) :=
  gapD2_2_sign alpha (t_lt_one_of_m_ge_six hm)

theorem gapE2_2_sign_concrete (alpha : ℝ) {m : ℕ} (hm : 6 ≤ m) :
    (gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ↔ (16 / 9 : ℝ) < alpha)
      ∧ (gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) = 0 ↔ alpha = (16 / 9))
      ∧ (0 < gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ↔ alpha < (16 / 9)) :=
  gapE2_2_sign alpha (t_lt_one_of_m_ge_six hm)

theorem gapD2_3_sign_concrete (alpha : ℝ) {m : ℕ} (hm : 6 ≤ m) :
    (gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ↔ (32 / 27 : ℝ) < alpha)
      ∧ (gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) = 0 ↔ alpha = (32 / 27))
      ∧ (0 < gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) ↔ alpha < (32 / 27)) :=
  gapD2_3_sign alpha (t_lt_one_of_m_ge_six hm)

theorem gapE2_3_sign_concrete (alpha : ℝ) {m : ℕ} (hm : 6 ≤ m) :
    (gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ↔ (32 / 27 : ℝ) < alpha)
      ∧ (gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) = 0 ↔ alpha = (32 / 27))
      ∧ (0 < gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) ↔ alpha < (32 / 27)) :=
  gapE2_3_sign alpha (t_lt_one_of_m_ge_six hm)

end BandJ2Stage8
