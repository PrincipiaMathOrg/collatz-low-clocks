import Collatz.Community.Ledger.EPeakDcThresholdsExt77
/- [lean-e] dc sign thresholds m=640..647 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Ext78/Ext79 unlanded, so imports
landed Ext77 instead (precedent Ext64 importing Ext62; statements
unchanged); proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt80

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m640 : epeakE 1741 640 < (1 + (8 / 3) * (2 / 3) ^ 640) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1741) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1741) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1741 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 639) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 640) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 641) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 640) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m640 {s : ℕ} (hs : 1741 ≤ s) :
    epeakE s 640 < (1 + (8 / 3) * (2 / 3) ^ 640) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m640

theorem dc_neg_of_ge_m640 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 640)) / 16 + G / (64 * 3 ^ 640))
        + epeakE s 640)
    (hs : 1741 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m640

theorem threshold_m641 : epeakE 1744 641 < (1 + (8 / 3) * (2 / 3) ^ 641) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1744) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1744) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1744 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 640) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 641) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 642) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 641) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m641 {s : ℕ} (hs : 1744 ≤ s) :
    epeakE s 641 < (1 + (8 / 3) * (2 / 3) ^ 641) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m641

theorem dc_neg_of_ge_m641 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 641)) / 16 + G / (64 * 3 ^ 641))
        + epeakE s 641)
    (hs : 1744 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m641

theorem threshold_m642 : epeakE 1746 642 < (1 + (8 / 3) * (2 / 3) ^ 642) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1746) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1746) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1746 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 641) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 642) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 643) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 642) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m642 {s : ℕ} (hs : 1746 ≤ s) :
    epeakE s 642 < (1 + (8 / 3) * (2 / 3) ^ 642) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m642

theorem dc_neg_of_ge_m642 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 642)) / 16 + G / (64 * 3 ^ 642))
        + epeakE s 642)
    (hs : 1746 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m642

theorem threshold_m643 : epeakE 1749 643 < (1 + (8 / 3) * (2 / 3) ^ 643) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1749) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1749) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1749 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 642) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 643) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 644) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 643) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m643 {s : ℕ} (hs : 1749 ≤ s) :
    epeakE s 643 < (1 + (8 / 3) * (2 / 3) ^ 643) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m643

theorem dc_neg_of_ge_m643 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 643)) / 16 + G / (64 * 3 ^ 643))
        + epeakE s 643)
    (hs : 1749 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m643

theorem threshold_m644 : epeakE 1752 644 < (1 + (8 / 3) * (2 / 3) ^ 644) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1752) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1752) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1752 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 643) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 644) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 645) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 644) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m644 {s : ℕ} (hs : 1752 ≤ s) :
    epeakE s 644 < (1 + (8 / 3) * (2 / 3) ^ 644) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m644

theorem dc_neg_of_ge_m644 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 644)) / 16 + G / (64 * 3 ^ 644))
        + epeakE s 644)
    (hs : 1752 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m644

theorem threshold_m645 : epeakE 1755 645 < (1 + (8 / 3) * (2 / 3) ^ 645) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1755) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1755) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1755 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 644) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 645) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 646) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 645) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m645 {s : ℕ} (hs : 1755 ≤ s) :
    epeakE s 645 < (1 + (8 / 3) * (2 / 3) ^ 645) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m645

theorem dc_neg_of_ge_m645 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 645)) / 16 + G / (64 * 3 ^ 645))
        + epeakE s 645)
    (hs : 1755 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m645

theorem threshold_m646 : epeakE 1757 646 < (1 + (8 / 3) * (2 / 3) ^ 646) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1757) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1757) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1757 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 645) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 646) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 647) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 646) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m646 {s : ℕ} (hs : 1757 ≤ s) :
    epeakE s 646 < (1 + (8 / 3) * (2 / 3) ^ 646) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m646

theorem dc_neg_of_ge_m646 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 646)) / 16 + G / (64 * 3 ^ 646))
        + epeakE s 646)
    (hs : 1757 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m646

theorem threshold_m647 : epeakE 1760 647 < (1 + (8 / 3) * (2 / 3) ^ 647) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1760) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1760) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1760 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 646) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 647) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 648) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 647) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m647 {s : ℕ} (hs : 1760 ≤ s) :
    epeakE s 647 < (1 + (8 / 3) * (2 / 3) ^ 647) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m647

theorem dc_neg_of_ge_m647 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 647)) / 16 + G / (64 * 3 ^ 647))
        + epeakE s 647)
    (hs : 1760 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m647

end CollatzConjecture.EPeakDcThresholdsExt80
