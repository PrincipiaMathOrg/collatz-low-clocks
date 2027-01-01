import Collatz.Community.Ledger.EPeakDcThresholdsExt78

-- [lean-e] dc sign thresholds m=648..655 (minimal s1 as stated in part,
-- exact-verified pattern), all-s corollaries and dc_neg consumers.
-- Importing landed EPeakDcThresholdsExt78 (Ext80 not yet landed; proof
-- uses only epeakE + Ext2 lemmas, precedent Ext72).
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt81

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m648 : epeakE 1763 648 < (1 + (8 / 3) * (2 / 3) ^ 648) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1763) = (((108 / 125 : ℝ)) ^ 128) ^ 13 * ((108 / 125 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1763) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1763 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 647) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 7 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 648) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 8 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 649) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 9 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 648) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 8 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m648 {s : ℕ} (hs : 1763 ≤ s) :
    epeakE s 648 < (1 + (8 / 3) * (2 / 3) ^ 648) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m648

theorem dc_neg_of_ge_m648 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 648)) / 16 + G / (64 * 3 ^ 648))
        + epeakE s 648)
    (hs : 1763 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m648


theorem threshold_m649 : epeakE 1765 649 < (1 + (8 / 3) * (2 / 3) ^ 649) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1765) = (((108 / 125 : ℝ)) ^ 128) ^ 13 * ((108 / 125 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1765) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1765 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 648) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 8 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 649) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 9 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 650) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 10 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 649) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 9 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m649 {s : ℕ} (hs : 1765 ≤ s) :
    epeakE s 649 < (1 + (8 / 3) * (2 / 3) ^ 649) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m649

theorem dc_neg_of_ge_m649 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 649)) / 16 + G / (64 * 3 ^ 649))
        + epeakE s 649)
    (hs : 1765 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m649


theorem threshold_m650 : epeakE 1768 650 < (1 + (8 / 3) * (2 / 3) ^ 650) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1768) = (((108 / 125 : ℝ)) ^ 128) ^ 13 * ((108 / 125 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1768) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1768 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 649) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 9 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 650) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 10 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 651) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 11 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 650) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 10 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m650 {s : ℕ} (hs : 1768 ≤ s) :
    epeakE s 650 < (1 + (8 / 3) * (2 / 3) ^ 650) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m650

theorem dc_neg_of_ge_m650 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 650)) / 16 + G / (64 * 3 ^ 650))
        + epeakE s 650)
    (hs : 1768 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m650


theorem threshold_m651 : epeakE 1771 651 < (1 + (8 / 3) * (2 / 3) ^ 651) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1771) = (((108 / 125 : ℝ)) ^ 128) ^ 13 * ((108 / 125 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1771) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1771 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 650) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 10 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 651) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 11 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 652) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 12 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 651) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m651 {s : ℕ} (hs : 1771 ≤ s) :
    epeakE s 651 < (1 + (8 / 3) * (2 / 3) ^ 651) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m651

theorem dc_neg_of_ge_m651 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 651)) / 16 + G / (64 * 3 ^ 651))
        + epeakE s 651)
    (hs : 1771 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m651


theorem threshold_m652 : epeakE 1773 652 < (1 + (8 / 3) * (2 / 3) ^ 652) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1773) = (((108 / 125 : ℝ)) ^ 128) ^ 13 * ((108 / 125 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1773) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1773 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 651) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 11 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 652) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 12 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 653) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 13 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 652) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 12 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m652 {s : ℕ} (hs : 1773 ≤ s) :
    epeakE s 652 < (1 + (8 / 3) * (2 / 3) ^ 652) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m652

theorem dc_neg_of_ge_m652 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 652)) / 16 + G / (64 * 3 ^ 652))
        + epeakE s 652)
    (hs : 1773 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m652


theorem threshold_m653 : epeakE 1776 653 < (1 + (8 / 3) * (2 / 3) ^ 653) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1776) = (((108 / 125 : ℝ)) ^ 128) ^ 13 * ((108 / 125 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1776) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1776 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 652) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 12 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 653) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 13 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 654) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 14 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 653) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 13 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m653 {s : ℕ} (hs : 1776 ≤ s) :
    epeakE s 653 < (1 + (8 / 3) * (2 / 3) ^ 653) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m653

theorem dc_neg_of_ge_m653 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 653)) / 16 + G / (64 * 3 ^ 653))
        + epeakE s 653)
    (hs : 1776 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m653


theorem threshold_m654 : epeakE 1779 654 < (1 + (8 / 3) * (2 / 3) ^ 654) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1779) = (((108 / 125 : ℝ)) ^ 128) ^ 13 * ((108 / 125 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1779) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1779 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 653) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 13 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 654) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 14 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 655) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 654) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m654 {s : ℕ} (hs : 1779 ≤ s) :
    epeakE s 654 < (1 + (8 / 3) * (2 / 3) ^ 654) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m654

theorem dc_neg_of_ge_m654 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 654)) / 16 + G / (64 * 3 ^ 654))
        + epeakE s 654)
    (hs : 1779 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m654


theorem threshold_m655 : epeakE 1782 655 < (1 + (8 / 3) * (2 / 3) ^ 655) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1782) = (((108 / 125 : ℝ)) ^ 128) ^ 13 * ((108 / 125 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1782) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1782 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 654) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 14 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 655) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 656) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 655) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m655 {s : ℕ} (hs : 1782 ≤ s) :
    epeakE s 655 < (1 + (8 / 3) * (2 / 3) ^ 655) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m655

theorem dc_neg_of_ge_m655 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 655)) / 16 + G / (64 * 3 ^ 655))
        + epeakE s 655)
    (hs : 1782 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m655


end CollatzConjecture.EPeakDcThresholdsExt81
