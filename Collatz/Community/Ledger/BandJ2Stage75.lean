import Mathlib
import Collatz.Community.Ledger.BandJ2Stage74

/-! Stage75 lean-282e40ac071f DO NOT SUBMIT until stage74 verdict:
hi2 ordering hi2(d=3) < hi2(d=2) < hi2(d=1) for 0 <= t <= 1/2,
so the single bound c < hi2(d=3) implies c below every hi2.
gap_other assembly, concrete predicate, persistence, gamma and
StepOnS are NOT established here. -/
namespace BandJ2Stage75

theorem hi2_3_lt_hi2_2 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    118 / 157 - (128 / 157) * t < 50 / 47 - (64 / 47) * t := by
  have h : (128 / 157 - 64 / 47 : ℝ) * t ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ ht0; norm_num
  linarith

theorem hi2_2_lt_hi2_1 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    50 / 47 - (64 / 47) * t < 22 / 13 - (32 / 13) * t := by
  have h : (64 / 47 - 32 / 13 : ℝ) * t ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ ht0; norm_num
  linarith

theorem hi2_3_lt_hi2_1 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    118 / 157 - (128 / 157) * t < 22 / 13 - (32 / 13) * t :=
  lt_trans (hi2_3_lt_hi2_2 ht0 ht1) (hi2_2_lt_hi2_1 ht0 ht1)

end BandJ2Stage75
