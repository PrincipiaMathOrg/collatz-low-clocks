import Mathlib
import Collatz.Community.Ledger.BandJ2Stage12
import Collatz.Community.Ledger.BandJ2Stage21

/-! Stage22 lean-282e40ac071f DO NOT SUBMIT until stage21 verdict:
concrete-alpha forms of the stage21 iff completions, via stage12
alpha_gt_iff/alpha_lt_iff/alpha_eq_iff. Mixed patterns, all-nonpos,
all-nonneg and none-zero for alpha = (3/2)^(m+2)*(1/2)^a are
characterized by (1/2)^a against T*(2/3)^(m+2),
T in {32/27, 16/9, 8/3} (m >= 6). Concrete CDEA predicate
identification and redundancy gap_other assembly NOT in this file;
persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage22

open BandJ2Stage1 BandJ2Stage12 BandJ2Stage21

theorem mixed_mid_concrete_iff {m a : ℕ} (hm : 6 ≤ m) :
    (0 < gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0) ↔
      (16 / 9 : ℝ) * (2 / 3) ^ (m + 2) < (1 / 2) ^ a ∧
        (1 / 2 : ℝ) ^ a < (8 / 3) * (2 / 3) ^ (m + 2) :=
  (mixed_mid_iff hm).trans (and_congr (alpha_gt_iff m a) (alpha_lt_iff m a))

theorem mixed_low_concrete_iff {m a : ℕ} (hm : 6 ≤ m) :
    (0 < gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0) ↔
      (32 / 27 : ℝ) * (2 / 3) ^ (m + 2) < (1 / 2) ^ a ∧
        (1 / 2 : ℝ) ^ a < (16 / 9) * (2 / 3) ^ (m + 2) :=
  (mixed_low_iff hm).trans (and_congr (alpha_gt_iff m a) (alpha_lt_iff m a))

theorem all_nonpos_concrete_iff {m a : ℕ} (hm : 6 ≤ m) :
    (gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ≤ 0 ∧
      gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ≤ 0 ∧
      gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ≤ 0 ∧
      gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ≤ 0 ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ≤ 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ≤ 0) ↔
      (8 / 3 : ℝ) * (2 / 3) ^ (m + 2) ≤ (1 / 2) ^ a := by
  rw [all_nonpos_iff hm]
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    exact not_lt.mpr h ((alpha_lt_iff m a).mpr hlt)
  · intro h
    by_contra hlt
    push_neg at hlt
    exact not_lt.mpr h ((alpha_lt_iff m a).mp hlt)

theorem all_nonneg_concrete_iff {m a : ℕ} (hm : 6 ≤ m) :
    (0 ≤ gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 ≤ gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 ≤ gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 ≤ gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 ≤ gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 ≤ gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))) ↔
      (1 / 2 : ℝ) ^ a ≤ (32 / 27) * (2 / 3) ^ (m + 2) := by
  rw [all_nonneg_iff hm]
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    exact not_lt.mpr h ((alpha_gt_iff m a).mpr hlt)
  · intro h
    by_contra hlt
    push_neg at hlt
    exact not_lt.mpr h ((alpha_gt_iff m a).mp hlt)

theorem none_zero_concrete_iff {m a : ℕ} (hm : 6 ≤ m) :
    (gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ≠ 0 ∧
      gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ≠ 0 ∧
      gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ≠ 0 ∧
      gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ≠ 0 ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ≠ 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ≠ 0) ↔
      (1 / 2 : ℝ) ^ a ≠ (32 / 27) * (2 / 3) ^ (m + 2) ∧
        (1 / 2 : ℝ) ^ a ≠ (16 / 9) * (2 / 3) ^ (m + 2) ∧
        (1 / 2 : ℝ) ^ a ≠ (8 / 3) * (2 / 3) ^ (m + 2) := by
  rw [none_zero_iff hm]
  constructor
  · rintro ⟨hlo, hmid, htop⟩
    exact ⟨fun heq => hlo ((alpha_eq_iff m a).mpr heq),
      fun heq => hmid ((alpha_eq_iff m a).mpr heq),
      fun heq => htop ((alpha_eq_iff m a).mpr heq)⟩
  · rintro ⟨hlo, hmid, htop⟩
    exact ⟨fun heq => hlo ((alpha_eq_iff m a).mp heq),
      fun heq => hmid ((alpha_eq_iff m a).mp heq),
      fun heq => htop ((alpha_eq_iff m a).mp heq)⟩

end BandJ2Stage22
