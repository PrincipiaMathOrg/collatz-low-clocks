import Collatz.Community.Ledger.EPeakDcThresholdsExt79

/- [lean-e] dc sign thresholds m=656..663 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext80/81 held by tcejvan19/unlanded at claim time, so imports landed Ext79 (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt82

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m656 : epeakE 1784 656 < (1 + (8 / 3) * (2 / 3) ^ 656) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1784) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1784) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1784 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 655) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 656) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 657) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 656) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m656 {s : ℕ} (hs : 1784 ≤ s) :
    epeakE s 656 < (1 + (8 / 3) * (2 / 3) ^ 656) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m656

theorem dc_neg_of_ge_m656 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 656)) / 16 + G / (64 * 3 ^ 656))
        + epeakE s 656)
    (hs : 1784 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m656

theorem threshold_m657 : epeakE 1787 657 < (1 + (8 / 3) * (2 / 3) ^ 657) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1787) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1787) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1787 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 656) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 657) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 658) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 657) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m657 {s : ℕ} (hs : 1787 ≤ s) :
    epeakE s 657 < (1 + (8 / 3) * (2 / 3) ^ 657) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m657

theorem dc_neg_of_ge_m657 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 657)) / 16 + G / (64 * 3 ^ 657))
        + epeakE s 657)
    (hs : 1787 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m657

theorem threshold_m658 : epeakE 1790 658 < (1 + (8 / 3) * (2 / 3) ^ 658) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1790) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1790) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1790 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 128 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 657) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 658) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 659) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 658) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m658 {s : ℕ} (hs : 1790 ≤ s) :
    epeakE s 658 < (1 + (8 / 3) * (2 / 3) ^ 658) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m658

theorem dc_neg_of_ge_m658 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 658)) / 16 + G / (64 * 3 ^ 658))
        + epeakE s 658)
    (hs : 1790 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m658

theorem threshold_m659 : epeakE 1792 659 < (1 + (8 / 3) * (2 / 3) ^ 659) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1792) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1792) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1792 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 658) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 659) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 660) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 659) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m659 {s : ℕ} (hs : 1792 ≤ s) :
    epeakE s 659 < (1 + (8 / 3) * (2 / 3) ^ 659) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m659

theorem dc_neg_of_ge_m659 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 659)) / 16 + G / (64 * 3 ^ 659))
        + epeakE s 659)
    (hs : 1792 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m659

theorem threshold_m660 : epeakE 1795 660 < (1 + (8 / 3) * (2 / 3) ^ 660) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1795) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1795) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1795 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 659) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 660) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 661) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 660) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m660 {s : ℕ} (hs : 1795 ≤ s) :
    epeakE s 660 < (1 + (8 / 3) * (2 / 3) ^ 660) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m660

theorem dc_neg_of_ge_m660 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 660)) / 16 + G / (64 * 3 ^ 660))
        + epeakE s 660)
    (hs : 1795 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m660

theorem threshold_m661 : epeakE 1798 661 < (1 + (8 / 3) * (2 / 3) ^ 661) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1798) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1798) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1798 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 660) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 661) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 662) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 661) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m661 {s : ℕ} (hs : 1798 ≤ s) :
    epeakE s 661 < (1 + (8 / 3) * (2 / 3) ^ 661) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m661

theorem dc_neg_of_ge_m661 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 661)) / 16 + G / (64 * 3 ^ 661))
        + epeakE s 661)
    (hs : 1798 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m661

theorem threshold_m662 : epeakE 1801 662 < (1 + (8 / 3) * (2 / 3) ^ 662) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1801) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1801) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1801 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 661) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 662) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 663) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 662) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m662 {s : ℕ} (hs : 1801 ≤ s) :
    epeakE s 662 < (1 + (8 / 3) * (2 / 3) ^ 662) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m662

theorem dc_neg_of_ge_m662 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 662)) / 16 + G / (64 * 3 ^ 662))
        + epeakE s 662)
    (hs : 1801 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m662

theorem threshold_m663 : epeakE 1803 663 < (1 + (8 / 3) * (2 / 3) ^ 663) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1803) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1803) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1803 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 662) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 663) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 664) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 663) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m663 {s : ℕ} (hs : 1803 ≤ s) :
    epeakE s 663 < (1 + (8 / 3) * (2 / 3) ^ 663) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m663

theorem dc_neg_of_ge_m663 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 663)) / 16 + G / (64 * 3 ^ 663))
        + epeakE s 663)
    (hs : 1803 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m663

end CollatzConjecture.EPeakDcThresholdsExt82
