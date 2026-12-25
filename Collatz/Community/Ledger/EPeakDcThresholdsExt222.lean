import Collatz.Community.Ledger.EPeakDcThresholdsExt210

-- [lean-e] dc sign thresholds m=1776..1783 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt210; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt222

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1776 : epeakE 4819 1776 < (1 + (8 / 3) * (2 / 3) ^ 1776) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4819) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4819) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4819 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1775) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1776) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1777) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1776) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1776 {s : ℕ} (hs : 4819 ≤ s) :
    epeakE s 1776 < (1 + (8 / 3) * (2 / 3) ^ 1776) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1776

theorem dc_neg_of_ge_m1776 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1776)) / 16 + G / (64 * 3 ^ 1776))
        + epeakE s 1776)
    (hs : 4819 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1776


theorem threshold_m1777 : epeakE 4822 1777 < (1 + (8 / 3) * (2 / 3) ^ 1777) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4822) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4822) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4822 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1776) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1777) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1778) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1777) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1777 {s : ℕ} (hs : 4822 ≤ s) :
    epeakE s 1777 < (1 + (8 / 3) * (2 / 3) ^ 1777) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1777

theorem dc_neg_of_ge_m1777 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1777)) / 16 + G / (64 * 3 ^ 1777))
        + epeakE s 1777)
    (hs : 4822 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1777


theorem threshold_m1778 : epeakE 4824 1778 < (1 + (8 / 3) * (2 / 3) ^ 1778) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4824) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4824) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4824 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1777) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1778) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1779) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1778) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1778 {s : ℕ} (hs : 4824 ≤ s) :
    epeakE s 1778 < (1 + (8 / 3) * (2 / 3) ^ 1778) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1778

theorem dc_neg_of_ge_m1778 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1778)) / 16 + G / (64 * 3 ^ 1778))
        + epeakE s 1778)
    (hs : 4824 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1778


theorem threshold_m1779 : epeakE 4827 1779 < (1 + (8 / 3) * (2 / 3) ^ 1779) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4827) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4827) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4827 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1778) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1779) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1780) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1779) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1779 {s : ℕ} (hs : 4827 ≤ s) :
    epeakE s 1779 < (1 + (8 / 3) * (2 / 3) ^ 1779) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1779

theorem dc_neg_of_ge_m1779 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1779)) / 16 + G / (64 * 3 ^ 1779))
        + epeakE s 1779)
    (hs : 4827 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1779


theorem threshold_m1780 : epeakE 4830 1780 < (1 + (8 / 3) * (2 / 3) ^ 1780) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4830) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4830) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4830 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1779) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1780) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1781) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1780) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1780 {s : ℕ} (hs : 4830 ≤ s) :
    epeakE s 1780 < (1 + (8 / 3) * (2 / 3) ^ 1780) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1780

theorem dc_neg_of_ge_m1780 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1780)) / 16 + G / (64 * 3 ^ 1780))
        + epeakE s 1780)
    (hs : 4830 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1780


theorem threshold_m1781 : epeakE 4833 1781 < (1 + (8 / 3) * (2 / 3) ^ 1781) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4833) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4833) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4833 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1780) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1781) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1782) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1781) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1781 {s : ℕ} (hs : 4833 ≤ s) :
    epeakE s 1781 < (1 + (8 / 3) * (2 / 3) ^ 1781) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1781

theorem dc_neg_of_ge_m1781 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1781)) / 16 + G / (64 * 3 ^ 1781))
        + epeakE s 1781)
    (hs : 4833 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1781


theorem threshold_m1782 : epeakE 4835 1782 < (1 + (8 / 3) * (2 / 3) ^ 1782) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4835) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4835) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4835 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1781) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1782) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1783) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1782) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1782 {s : ℕ} (hs : 4835 ≤ s) :
    epeakE s 1782 < (1 + (8 / 3) * (2 / 3) ^ 1782) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1782

theorem dc_neg_of_ge_m1782 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1782)) / 16 + G / (64 * 3 ^ 1782))
        + epeakE s 1782)
    (hs : 4835 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1782


theorem threshold_m1783 : epeakE 4838 1783 < (1 + (8 / 3) * (2 / 3) ^ 1783) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4838) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4838) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4838 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1782) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1783) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1784) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1783) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1783 {s : ℕ} (hs : 4838 ≤ s) :
    epeakE s 1783 < (1 + (8 / 3) * (2 / 3) ^ 1783) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1783

theorem dc_neg_of_ge_m1783 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1783)) / 16 + G / (64 * 3 ^ 1783))
        + epeakE s 1783)
    (hs : 4838 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1783


end CollatzConjecture.EPeakDcThresholdsExt222
