import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage7
import Collatz.Community.Ledger.BandJ2Stage25
import Collatz.Community.Ledger.BandJ2Stage26

/-! Stage27 lean-282e40ac071f DO NOT SUBMIT until stage26 verdict:
two-sided concrete-t bounds for the six j=2 gaps, assembling
stage25 (upper, 0 <= t < 1) and stage26 (lower, t <= 256/6561):
for m >= 6, c*|alpha-T| <= |gap| <= C*|alpha-T| with the
stage25/26 constants. Concrete CDEA predicate identification and
redundancy gap_other assembly NOT in this file;
persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage27

open BandJ2Stage1 BandJ2Stage7 BandJ2Stage25 BandJ2Stage26

theorem gapD2_1_abs_two_sided_concrete {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    (19171/18954 : ℝ) * |alpha - (8/3 : ℝ)| ≤
        |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
        (27/26 : ℝ) * |alpha - (8/3 : ℝ)| :=
  ⟨gapD2_1_abs_ge_concrete hm,
    gapD2_1_abs_le (le_of_lt (t_pos m)) (t_lt_one_of_m_ge_six hm)⟩

theorem gapE2_1_abs_two_sided_concrete {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    (6305/4374 : ℝ) * |alpha - (8/3 : ℝ)| ≤
        |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
        (3/2 : ℝ) * |alpha - (8/3 : ℝ)| :=
  ⟨gapE2_1_abs_ge_concrete hm,
    gapE2_1_abs_le (le_of_lt (t_pos m)) (t_lt_one_of_m_ge_six hm)⟩

theorem gapD2_2_abs_two_sided_concrete {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    (58025/45684 : ℝ) * |alpha - (16/9 : ℝ)| ≤
        |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
        (243/188 : ℝ) * |alpha - (16/9 : ℝ)| :=
  ⟨gapD2_2_abs_ge_concrete hm,
    gapD2_2_abs_le (le_of_lt (t_pos m)) (t_lt_one_of_m_ge_six hm)⟩

theorem gapE2_2_abs_two_sided_concrete {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    (6305/2916 : ℝ) * |alpha - (16/9 : ℝ)| ≤
        |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
        (9/4 : ℝ) * |alpha - (16/9 : ℝ)| :=
  ⟨gapE2_2_abs_ge_concrete hm,
    gapE2_2_abs_le (le_of_lt (t_pos m)) (t_lt_one_of_m_ge_six hm)⟩

theorem gapD2_3_abs_two_sided_concrete {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    (175099/101736 : ℝ) * |alpha - (32/27 : ℝ)| ≤
        |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
        (2187/1256 : ℝ) * |alpha - (32/27 : ℝ)| :=
  ⟨gapD2_3_abs_ge_concrete hm,
    gapD2_3_abs_le (le_of_lt (t_pos m)) (t_lt_one_of_m_ge_six hm)⟩

theorem gapE2_3_abs_two_sided_concrete {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    (6305/1944 : ℝ) * |alpha - (32/27 : ℝ)| ≤
        |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
        (27/8 : ℝ) * |alpha - (32/27 : ℝ)| :=
  ⟨gapE2_3_abs_ge_concrete hm,
    gapE2_3_abs_le (le_of_lt (t_pos m)) (t_lt_one_of_m_ge_six hm)⟩

end BandJ2Stage27
