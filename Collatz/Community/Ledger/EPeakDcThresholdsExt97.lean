import Collatz.Community.Ledger.EPeakDcThresholdsExt95

/- [lean-e] dc sign thresholds m=776..783 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt95; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt97

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m776 : epeakE 2109 776 < (1 + (8 / 3) * (2 / 3) ^ 776) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2109) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2109) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2109 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 775) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 776) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 777) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 776) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m776 {s : ℕ} (hs : 2109 ≤ s) :
    epeakE s 776 < (1 + (8 / 3) * (2 / 3) ^ 776) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m776

theorem dc_neg_of_ge_m776 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 776)) / 16 + G / (64 * 3 ^ 776))
        + epeakE s 776)
    (hs : 2109 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m776

theorem threshold_m777 : epeakE 2112 777 < (1 + (8 / 3) * (2 / 3) ^ 777) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2112) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2112) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2112 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 776) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 777) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 778) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 777) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m777 {s : ℕ} (hs : 2112 ≤ s) :
    epeakE s 777 < (1 + (8 / 3) * (2 / 3) ^ 777) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m777

theorem dc_neg_of_ge_m777 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 777)) / 16 + G / (64 * 3 ^ 777))
        + epeakE s 777)
    (hs : 2112 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m777

theorem threshold_m778 : epeakE 2115 778 < (1 + (8 / 3) * (2 / 3) ^ 778) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2115) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2115) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2115 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 777) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 778) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 779) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 778) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m778 {s : ℕ} (hs : 2115 ≤ s) :
    epeakE s 778 < (1 + (8 / 3) * (2 / 3) ^ 778) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m778

theorem dc_neg_of_ge_m778 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 778)) / 16 + G / (64 * 3 ^ 778))
        + epeakE s 778)
    (hs : 2115 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m778

theorem threshold_m779 : epeakE 2118 779 < (1 + (8 / 3) * (2 / 3) ^ 779) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2118) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2118) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2118 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 778) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 779) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 780) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 779) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m779 {s : ℕ} (hs : 2118 ≤ s) :
    epeakE s 779 < (1 + (8 / 3) * (2 / 3) ^ 779) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m779

theorem dc_neg_of_ge_m779 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 779)) / 16 + G / (64 * 3 ^ 779))
        + epeakE s 779)
    (hs : 2118 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m779

theorem threshold_m780 : epeakE 2120 780 < (1 + (8 / 3) * (2 / 3) ^ 780) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2120) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2120) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2120 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 779) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 780) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 781) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 780) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m780 {s : ℕ} (hs : 2120 ≤ s) :
    epeakE s 780 < (1 + (8 / 3) * (2 / 3) ^ 780) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m780

theorem dc_neg_of_ge_m780 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 780)) / 16 + G / (64 * 3 ^ 780))
        + epeakE s 780)
    (hs : 2120 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m780

theorem threshold_m781 : epeakE 2123 781 < (1 + (8 / 3) * (2 / 3) ^ 781) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2123) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2123) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2123 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 780) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 781) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 782) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 781) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m781 {s : ℕ} (hs : 2123 ≤ s) :
    epeakE s 781 < (1 + (8 / 3) * (2 / 3) ^ 781) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m781

theorem dc_neg_of_ge_m781 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 781)) / 16 + G / (64 * 3 ^ 781))
        + epeakE s 781)
    (hs : 2123 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m781

theorem threshold_m782 : epeakE 2126 782 < (1 + (8 / 3) * (2 / 3) ^ 782) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2126) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2126) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2126 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 781) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 782) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 783) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 782) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m782 {s : ℕ} (hs : 2126 ≤ s) :
    epeakE s 782 < (1 + (8 / 3) * (2 / 3) ^ 782) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m782

theorem dc_neg_of_ge_m782 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 782)) / 16 + G / (64 * 3 ^ 782))
        + epeakE s 782)
    (hs : 2126 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m782

theorem threshold_m783 : epeakE 2128 783 < (1 + (8 / 3) * (2 / 3) ^ 783) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2128) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2128) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2128 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 782) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 783) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 784) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 783) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m783 {s : ℕ} (hs : 2128 ≤ s) :
    epeakE s 783 < (1 + (8 / 3) * (2 / 3) ^ 783) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m783

theorem dc_neg_of_ge_m783 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 783)) / 16 + G / (64 * 3 ^ 783))
        + epeakE s 783)
    (hs : 2128 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m783

end CollatzConjecture.EPeakDcThresholdsExt97
