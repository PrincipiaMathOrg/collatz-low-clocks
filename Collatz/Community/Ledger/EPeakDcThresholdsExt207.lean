import Collatz.Community.Ledger.EPeakDcThresholdsExt199

/- [lean-e] dc sign thresholds m=1656..1663 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt199; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt207

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1656 : epeakE 4494 1656 < (1 + (8 / 3) * (2 / 3) ^ 1656) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4494) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4494) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4494 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1655) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1656) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1657) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1656) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1656 {s : ℕ} (hs : 4494 ≤ s) :
    epeakE s 1656 < (1 + (8 / 3) * (2 / 3) ^ 1656) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1656

theorem dc_neg_of_ge_m1656 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1656)) / 16 + G / (64 * 3 ^ 1656))
        + epeakE s 1656)
    (hs : 4494 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1656

theorem threshold_m1657 : epeakE 4497 1657 < (1 + (8 / 3) * (2 / 3) ^ 1657) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4497) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4497) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4497 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1656) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1657) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1658) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1657) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1657 {s : ℕ} (hs : 4497 ≤ s) :
    epeakE s 1657 < (1 + (8 / 3) * (2 / 3) ^ 1657) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1657

theorem dc_neg_of_ge_m1657 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1657)) / 16 + G / (64 * 3 ^ 1657))
        + epeakE s 1657)
    (hs : 4497 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1657

theorem threshold_m1658 : epeakE 4499 1658 < (1 + (8 / 3) * (2 / 3) ^ 1658) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4499) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4499) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4499 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1657) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1658) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1659) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1658) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1658 {s : ℕ} (hs : 4499 ≤ s) :
    epeakE s 1658 < (1 + (8 / 3) * (2 / 3) ^ 1658) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1658

theorem dc_neg_of_ge_m1658 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1658)) / 16 + G / (64 * 3 ^ 1658))
        + epeakE s 1658)
    (hs : 4499 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1658

theorem threshold_m1659 : epeakE 4502 1659 < (1 + (8 / 3) * (2 / 3) ^ 1659) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4502) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4502) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4502 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1658) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1659) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1660) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1659) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1659 {s : ℕ} (hs : 4502 ≤ s) :
    epeakE s 1659 < (1 + (8 / 3) * (2 / 3) ^ 1659) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1659

theorem dc_neg_of_ge_m1659 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1659)) / 16 + G / (64 * 3 ^ 1659))
        + epeakE s 1659)
    (hs : 4502 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1659

theorem threshold_m1660 : epeakE 4505 1660 < (1 + (8 / 3) * (2 / 3) ^ 1660) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4505) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4505) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4505 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1659) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1660) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1661) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1660) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1660 {s : ℕ} (hs : 4505 ≤ s) :
    epeakE s 1660 < (1 + (8 / 3) * (2 / 3) ^ 1660) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1660

theorem dc_neg_of_ge_m1660 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1660)) / 16 + G / (64 * 3 ^ 1660))
        + epeakE s 1660)
    (hs : 4505 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1660

theorem threshold_m1661 : epeakE 4507 1661 < (1 + (8 / 3) * (2 / 3) ^ 1661) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4507) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4507) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4507 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1660) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1661) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1662) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1661) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1661 {s : ℕ} (hs : 4507 ≤ s) :
    epeakE s 1661 < (1 + (8 / 3) * (2 / 3) ^ 1661) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1661

theorem dc_neg_of_ge_m1661 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1661)) / 16 + G / (64 * 3 ^ 1661))
        + epeakE s 1661)
    (hs : 4507 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1661

theorem threshold_m1662 : epeakE 4510 1662 < (1 + (8 / 3) * (2 / 3) ^ 1662) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4510) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4510) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4510 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1661) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1662) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1663) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1662) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1662 {s : ℕ} (hs : 4510 ≤ s) :
    epeakE s 1662 < (1 + (8 / 3) * (2 / 3) ^ 1662) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1662

theorem dc_neg_of_ge_m1662 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1662)) / 16 + G / (64 * 3 ^ 1662))
        + epeakE s 1662)
    (hs : 4510 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1662

theorem threshold_m1663 : epeakE 4513 1663 < (1 + (8 / 3) * (2 / 3) ^ 1663) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4513) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4513) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4513 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1662) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1663) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1664) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1663) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1663 {s : ℕ} (hs : 4513 ≤ s) :
    epeakE s 1663 < (1 + (8 / 3) * (2 / 3) ^ 1663) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1663

theorem dc_neg_of_ge_m1663 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1663)) / 16 + G / (64 * 3 ^ 1663))
        + epeakE s 1663)
    (hs : 4513 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1663

end CollatzConjecture.EPeakDcThresholdsExt207
