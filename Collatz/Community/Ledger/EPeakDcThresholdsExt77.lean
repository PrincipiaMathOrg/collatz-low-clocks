import Collatz.Community.Ledger.EPeakDcThresholdsExt75

/- [lean-e] dc sign thresholds m=616..623 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext76 held/unlanded at claim time, so imports landed Ext75 (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt77

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m616 : epeakE 1676 616 < (1 + (8 / 3) * (2 / 3) ^ 616) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1676) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1676) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1676 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 615) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 616) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 617) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 616) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m616 {s : ℕ} (hs : 1676 ≤ s) :
    epeakE s 616 < (1 + (8 / 3) * (2 / 3) ^ 616) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m616

theorem dc_neg_of_ge_m616 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 616)) / 16 + G / (64 * 3 ^ 616))
        + epeakE s 616)
    (hs : 1676 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m616

theorem threshold_m617 : epeakE 1679 617 < (1 + (8 / 3) * (2 / 3) ^ 617) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1679) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1679) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1679 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 616) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 617) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 618) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 617) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m617 {s : ℕ} (hs : 1679 ≤ s) :
    epeakE s 617 < (1 + (8 / 3) * (2 / 3) ^ 617) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m617

theorem dc_neg_of_ge_m617 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 617)) / 16 + G / (64 * 3 ^ 617))
        + epeakE s 617)
    (hs : 1679 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m617

theorem threshold_m618 : epeakE 1681 618 < (1 + (8 / 3) * (2 / 3) ^ 618) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1681) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1681) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1681 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 617) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 618) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 619) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 618) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m618 {s : ℕ} (hs : 1681 ≤ s) :
    epeakE s 618 < (1 + (8 / 3) * (2 / 3) ^ 618) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m618

theorem dc_neg_of_ge_m618 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 618)) / 16 + G / (64 * 3 ^ 618))
        + epeakE s 618)
    (hs : 1681 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m618

theorem threshold_m619 : epeakE 1684 619 < (1 + (8 / 3) * (2 / 3) ^ 619) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1684) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1684) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1684 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 618) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 619) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 620) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 619) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m619 {s : ℕ} (hs : 1684 ≤ s) :
    epeakE s 619 < (1 + (8 / 3) * (2 / 3) ^ 619) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m619

theorem dc_neg_of_ge_m619 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 619)) / 16 + G / (64 * 3 ^ 619))
        + epeakE s 619)
    (hs : 1684 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m619

theorem threshold_m620 : epeakE 1687 620 < (1 + (8 / 3) * (2 / 3) ^ 620) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1687) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1687) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1687 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 619) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 620) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 621) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 620) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m620 {s : ℕ} (hs : 1687 ≤ s) :
    epeakE s 620 < (1 + (8 / 3) * (2 / 3) ^ 620) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m620

theorem dc_neg_of_ge_m620 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 620)) / 16 + G / (64 * 3 ^ 620))
        + epeakE s 620)
    (hs : 1687 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m620

theorem threshold_m621 : epeakE 1689 621 < (1 + (8 / 3) * (2 / 3) ^ 621) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1689) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1689) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1689 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 620) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 621) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 622) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 621) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m621 {s : ℕ} (hs : 1689 ≤ s) :
    epeakE s 621 < (1 + (8 / 3) * (2 / 3) ^ 621) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m621

theorem dc_neg_of_ge_m621 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 621)) / 16 + G / (64 * 3 ^ 621))
        + epeakE s 621)
    (hs : 1689 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m621

theorem threshold_m622 : epeakE 1692 622 < (1 + (8 / 3) * (2 / 3) ^ 622) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1692) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1692) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1692 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 621) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 622) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 623) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 622) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m622 {s : ℕ} (hs : 1692 ≤ s) :
    epeakE s 622 < (1 + (8 / 3) * (2 / 3) ^ 622) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m622

theorem dc_neg_of_ge_m622 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 622)) / 16 + G / (64 * 3 ^ 622))
        + epeakE s 622)
    (hs : 1692 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m622

theorem threshold_m623 : epeakE 1695 623 < (1 + (8 / 3) * (2 / 3) ^ 623) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1695) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1695) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1695 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 622) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 623) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 624) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 623) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m623 {s : ℕ} (hs : 1695 ≤ s) :
    epeakE s 623 < (1 + (8 / 3) * (2 / 3) ^ 623) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m623

theorem dc_neg_of_ge_m623 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 623)) / 16 + G / (64 * 3 ^ 623))
        + epeakE s 623)
    (hs : 1695 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m623

end CollatzConjecture.EPeakDcThresholdsExt77
