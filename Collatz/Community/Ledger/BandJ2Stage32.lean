import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage27

/-! Stage32 lean-282e40ac071f DO NOT SUBMIT until stage27 verdict:
concrete-alpha two-sided bounds, instantiating stage27 at
alpha = (3/2)^(m+2) * (1/2)^a, t = (2/3)^(m+2), m >= 6:
c*|alpha-T| <= |gap| <= C*|alpha-T| for all six j=2 gaps with
stage27 constants. Concrete CDEA predicate identification and
redundancy gap_other assembly NOT in this file;
persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage32

open BandJ2Stage1 BandJ2Stage27

theorem gapD2_1_abs_two_sided_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) :
    (19171/18954 : ℝ) * |((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) - (8/3 : ℝ)| ≤
        |gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| ≤
        (27/26 : ℝ) * |((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) - (8/3 : ℝ)| :=
  gapD2_1_abs_two_sided_concrete hm

theorem gapE2_1_abs_two_sided_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) :
    (6305/4374 : ℝ) * |((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) - (8/3 : ℝ)| ≤
        |gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| ≤
        (3/2 : ℝ) * |((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) - (8/3 : ℝ)| :=
  gapE2_1_abs_two_sided_concrete hm

theorem gapD2_2_abs_two_sided_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) :
    (58025/45684 : ℝ) * |((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) - (16/9 : ℝ)| ≤
        |gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| ≤
        (243/188 : ℝ) * |((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) - (16/9 : ℝ)| :=
  gapD2_2_abs_two_sided_concrete hm

theorem gapE2_2_abs_two_sided_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) :
    (6305/2916 : ℝ) * |((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) - (16/9 : ℝ)| ≤
        |gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| ≤
        (9/4 : ℝ) * |((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) - (16/9 : ℝ)| :=
  gapE2_2_abs_two_sided_concrete hm

theorem gapD2_3_abs_two_sided_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) :
    (175099/101736 : ℝ) * |((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) - (32/27 : ℝ)| ≤
        |gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| ≤
        (2187/1256 : ℝ) * |((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) - (32/27 : ℝ)| :=
  gapD2_3_abs_two_sided_concrete hm

theorem gapE2_3_abs_two_sided_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) :
    (6305/1944 : ℝ) * |((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) - (32/27 : ℝ)| ≤
        |gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| ≤
        (27/8 : ℝ) * |((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) - (32/27 : ℝ)| :=
  gapE2_3_abs_two_sided_concrete hm


end BandJ2Stage32
