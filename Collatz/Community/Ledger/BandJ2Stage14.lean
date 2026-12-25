import Mathlib
import Collatz.Community.Ledger.BandJ2Stage10
import Collatz.Community.Ledger.BandJ2Stage11

/-! Stage14 draft lean-282e40ac071f DO NOT SUBMIT until stage13 verdict:
common-band assembly in concrete alpha. If (4/3) * t <= (1/2)^a and
(1/2)^a <= (16/9) * t with t = (2/3)^(m+2), then alpha =
(3/2)^(m+2) * (1/2)^a lies in [4/3, 16/9] (stage11 alpha * t =
(1/2)^a), so all six sharp j=2 band-abs bounds hold at once
(stage10 band_all). Concrete CDEA predicate identification NOT in
this file; persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage14

open BandJ2Stage1 BandJ2Stage10 BandJ2Stage11

theorem alpha_mem_band_of {m a : ℕ}
    (hlo : (4 / 3 : ℝ) * (2 / 3) ^ (m + 2) ≤ (1 / 2) ^ a)
    (hhi : (1 / 2 : ℝ) ^ a ≤ (16 / 9) * (2 / 3) ^ (m + 2)) :
    (4 / 3 : ℝ) ≤ (3 / 2) ^ (m + 2) * (1 / 2) ^ a ∧
      (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a ≤ (16 / 9 : ℝ) := by
  have ht : (0 : ℝ) < (2 / 3) ^ (m + 2) := pow_pos (by norm_num) _
  constructor
  · by_contra h
    push_neg at h
    have h2 := mul_lt_mul_of_pos_right h ht
    rw [alpha_mul_t] at h2
    linarith
  · by_contra h
    push_neg at h
    have h2 := mul_lt_mul_of_pos_right h ht
    rw [alpha_mul_t] at h2
    linarith

theorem band_all_concrete_alpha {m a : ℕ} (hm : 6 ≤ m)
    (hlo : (4 / 3 : ℝ) * (2 / 3) ^ (m + 2) ≤ (1 / 2) ^ a)
    (hhi : (1 / 2 : ℝ) ^ a ≤ (16 / 9) * (2 / 3) ^ (m + 2)) :
    |gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2))| ≤ 18 / 13 ∧
      |gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2))| ≤ 2 ∧
      |gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2))| ≤ 54 / 47 ∧
      |gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2))| ≤ 2 ∧
      |gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2))| ≤ 162 / 157 ∧
      |gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2))| ≤ 2 :=
  band_all hm (alpha_mem_band_of hlo hhi).1 (alpha_mem_band_of hlo hhi).2

end BandJ2Stage14
