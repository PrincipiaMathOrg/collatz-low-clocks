import Mathlib
import Collatz.Community.Ledger.BandJ2Stage8
import Collatz.Community.Ledger.BandJ2Stage13

/-! Stage21 lean-282e40ac071f DO NOT SUBMIT until stage20 verdict:
iff completions of the j=2 sign table. Mixed patterns characterize
the open bands (16/9, 8/3) and (32/27, 16/9); all gaps nonpositive
iff alpha >= 8/3; all gaps nonnegative iff alpha <= 32/27; no gap
zero iff alpha avoids {32/27, 16/9, 8/3} (m >= 6,
t = (2/3)^(m+2)). Concrete CDEA predicate identification and
redundancy gap_other assembly NOT in this file;
persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage21

open BandJ2Stage1 BandJ2Stage8 BandJ2Stage13

theorem mixed_mid_iff {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m) :
    (0 < gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0) ↔
      (16 / 9 : ℝ) < alpha ∧ alpha < (8 / 3 : ℝ) := by
  constructor
  · intro h
    exact ⟨(gapD2_2_sign_concrete alpha hm).1.mp h.2.2.1,
      (gapD2_1_sign_concrete alpha hm).2.2.mp h.1⟩
  · rintro ⟨hlo, hhi⟩
    exact mixed_band_mid hm hlo hhi

theorem mixed_low_iff {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m) :
    (0 < gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0) ↔
      (32 / 27 : ℝ) < alpha ∧ alpha < (16 / 9 : ℝ) := by
  constructor
  · intro h
    exact ⟨(gapD2_3_sign_concrete alpha hm).1.mp h.2.2.2.2.1,
      (gapD2_2_sign_concrete alpha hm).2.2.mp h.2.2.1⟩
  · rintro ⟨hlo, hhi⟩
    exact mixed_band_low hm hlo hhi

theorem all_nonpos_iff {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m) :
    (gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ≤ 0 ∧
      gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ≤ 0 ∧
      gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ≤ 0 ∧
      gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ≤ 0 ∧
      gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) ≤ 0 ∧
      gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) ≤ 0) ↔
      (8 / 3 : ℝ) ≤ alpha := by
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    exact not_lt.mpr h.1 ((gapD2_1_sign_concrete alpha hm).2.2.mpr hlt)
  · intro h
    have hd1 : gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ≤ 0 := by
      rcases h.lt_or_eq with hlt | heq
      · exact ((gapD2_1_sign_concrete alpha hm).1.mpr hlt).le
      · exact le_of_eq ((gapD2_1_sign_concrete alpha hm).2.1.mpr heq.symm)
    have he1 : gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ≤ 0 := by
      rcases h.lt_or_eq with hlt | heq
      · exact ((gapE2_1_sign_concrete alpha hm).1.mpr hlt).le
      · exact le_of_eq ((gapE2_1_sign_concrete alpha hm).2.1.mpr heq.symm)
    exact ⟨hd1, he1,
      ((gapD2_2_sign_concrete alpha hm).1.mpr (by linarith)).le,
      ((gapE2_2_sign_concrete alpha hm).1.mpr (by linarith)).le,
      ((gapD2_3_sign_concrete alpha hm).1.mpr (by linarith)).le,
      ((gapE2_3_sign_concrete alpha hm).1.mpr (by linarith)).le⟩

theorem all_nonneg_iff {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m) :
    (0 ≤ gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 ≤ gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 ≤ gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 ≤ gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 ≤ gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 ≤ gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))) ↔
      alpha ≤ (32 / 27 : ℝ) := by
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    exact not_lt.mpr h.2.2.2.2.1
      ((gapD2_3_sign_concrete alpha hm).1.mpr hlt)
  · intro h
    have hd3 : 0 ≤ gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) := by
      rcases h.lt_or_eq with hlt | heq
      · exact ((gapD2_3_sign_concrete alpha hm).2.2.mpr hlt).le
      · exact le_of_eq ((gapD2_3_sign_concrete alpha hm).2.1.mpr heq).symm
    have he3 : 0 ≤ gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) := by
      rcases h.lt_or_eq with hlt | heq
      · exact ((gapE2_3_sign_concrete alpha hm).2.2.mpr hlt).le
      · exact le_of_eq ((gapE2_3_sign_concrete alpha hm).2.1.mpr heq).symm
    exact ⟨((gapD2_1_sign_concrete alpha hm).2.2.mpr (by linarith)).le,
      ((gapE2_1_sign_concrete alpha hm).2.2.mpr (by linarith)).le,
      ((gapD2_2_sign_concrete alpha hm).2.2.mpr (by linarith)).le,
      ((gapE2_2_sign_concrete alpha hm).2.2.mpr (by linarith)).le,
      hd3, he3⟩

theorem none_zero_iff {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m) :
    (gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ≠ 0 ∧
      gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ≠ 0 ∧
      gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ≠ 0 ∧
      gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ≠ 0 ∧
      gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) ≠ 0 ∧
      gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) ≠ 0) ↔
      alpha ≠ (32 / 27 : ℝ) ∧ alpha ≠ (16 / 9 : ℝ) ∧
        alpha ≠ (8 / 3 : ℝ) := by
  constructor
  · intro h
    refine ⟨fun heq => h.2.2.2.2.1
        ((gapD2_3_sign_concrete alpha hm).2.1.mpr heq),
      fun heq => h.2.2.1 ((gapD2_2_sign_concrete alpha hm).2.1.mpr heq),
      fun heq => h.1 ((gapD2_1_sign_concrete alpha hm).2.1.mpr heq)⟩
  · rintro ⟨hlo, hmid, htop⟩
    exact ⟨fun hz => htop ((gapD2_1_sign_concrete alpha hm).2.1.mp hz),
      fun hz => htop ((gapE2_1_sign_concrete alpha hm).2.1.mp hz),
      fun hz => hmid ((gapD2_2_sign_concrete alpha hm).2.1.mp hz),
      fun hz => hmid ((gapE2_2_sign_concrete alpha hm).2.1.mp hz),
      fun hz => hlo ((gapD2_3_sign_concrete alpha hm).2.1.mp hz),
      fun hz => hlo ((gapE2_3_sign_concrete alpha hm).2.1.mp hz)⟩

end BandJ2Stage21
