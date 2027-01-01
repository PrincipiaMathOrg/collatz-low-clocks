import Collatz.Community.Ledger.EPeakDcThresholdsExt73

/- [lean-e] dc sign thresholds m=608..615 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt73; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt76

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m608 : epeakE 1654 608 < (1 + (8 / 3) * (2 / 3) ^ 608) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1654) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1654) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1654 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 607) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 608) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 609) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 608) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m608 {s : ℕ} (hs : 1654 ≤ s) :
    epeakE s 608 < (1 + (8 / 3) * (2 / 3) ^ 608) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m608

theorem dc_neg_of_ge_m608 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 608)) / 16 + G / (64 * 3 ^ 608))
        + epeakE s 608)
    (hs : 1654 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m608

theorem threshold_m609 : epeakE 1657 609 < (1 + (8 / 3) * (2 / 3) ^ 609) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1657) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1657) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1657 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 608) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 609) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 610) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 609) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m609 {s : ℕ} (hs : 1657 ≤ s) :
    epeakE s 609 < (1 + (8 / 3) * (2 / 3) ^ 609) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m609

theorem dc_neg_of_ge_m609 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 609)) / 16 + G / (64 * 3 ^ 609))
        + epeakE s 609)
    (hs : 1657 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m609

theorem threshold_m610 : epeakE 1660 610 < (1 + (8 / 3) * (2 / 3) ^ 610) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1660) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1660) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1660 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 609) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 610) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 611) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 610) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m610 {s : ℕ} (hs : 1660 ≤ s) :
    epeakE s 610 < (1 + (8 / 3) * (2 / 3) ^ 610) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m610

theorem dc_neg_of_ge_m610 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 610)) / 16 + G / (64 * 3 ^ 610))
        + epeakE s 610)
    (hs : 1660 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m610

theorem threshold_m611 : epeakE 1662 611 < (1 + (8 / 3) * (2 / 3) ^ 611) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1662) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1662) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1662 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 610) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 611) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 612) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 611) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m611 {s : ℕ} (hs : 1662 ≤ s) :
    epeakE s 611 < (1 + (8 / 3) * (2 / 3) ^ 611) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m611

theorem dc_neg_of_ge_m611 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 611)) / 16 + G / (64 * 3 ^ 611))
        + epeakE s 611)
    (hs : 1662 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m611

theorem threshold_m612 : epeakE 1665 612 < (1 + (8 / 3) * (2 / 3) ^ 612) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1665) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1665) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1665 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 611) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 612) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 613) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 612) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m612 {s : ℕ} (hs : 1665 ≤ s) :
    epeakE s 612 < (1 + (8 / 3) * (2 / 3) ^ 612) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m612

theorem dc_neg_of_ge_m612 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 612)) / 16 + G / (64 * 3 ^ 612))
        + epeakE s 612)
    (hs : 1665 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m612

theorem threshold_m613 : epeakE 1668 613 < (1 + (8 / 3) * (2 / 3) ^ 613) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1668) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1668) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1668 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 612) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 613) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 614) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 613) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m613 {s : ℕ} (hs : 1668 ≤ s) :
    epeakE s 613 < (1 + (8 / 3) * (2 / 3) ^ 613) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m613

theorem dc_neg_of_ge_m613 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 613)) / 16 + G / (64 * 3 ^ 613))
        + epeakE s 613)
    (hs : 1668 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m613

theorem threshold_m614 : epeakE 1671 614 < (1 + (8 / 3) * (2 / 3) ^ 614) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1671) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1671) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1671 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 613) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 614) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 615) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 614) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m614 {s : ℕ} (hs : 1671 ≤ s) :
    epeakE s 614 < (1 + (8 / 3) * (2 / 3) ^ 614) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m614

theorem dc_neg_of_ge_m614 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 614)) / 16 + G / (64 * 3 ^ 614))
        + epeakE s 614)
    (hs : 1671 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m614

theorem threshold_m615 : epeakE 1673 615 < (1 + (8 / 3) * (2 / 3) ^ 615) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1673) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1673) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1673 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 614) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 615) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 616) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 615) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m615 {s : ℕ} (hs : 1673 ≤ s) :
    epeakE s 615 < (1 + (8 / 3) * (2 / 3) ^ 615) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m615

theorem dc_neg_of_ge_m615 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 615)) / 16 + G / (64 * 3 ^ 615))
        + epeakE s 615)
    (hs : 1673 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m615

end CollatzConjecture.EPeakDcThresholdsExt76
